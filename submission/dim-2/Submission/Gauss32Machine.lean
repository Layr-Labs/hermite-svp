import Submission.Input
import Submission.Gauss
import Submission.Iterations

namespace HermiteSVP.Gauss32

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-- 32-instruction negated-norm unified `k ∈ {1, 2}` branchless 2D Gauss solver (`W = 496, S = 3584`). -/
def image : Image := ⟨[
  0x00853483, --  0: 0x1000 ld   x9,  8(x10)
  0x01053403, --  1: 0x1004 ld   x8,  16(x10)
  0x01853983, --  2: 0x1008 ld   x19, 24(x10)
  0x02053903, --  3: 0x100c ld   x18, 32(x10)
  0x02840333, --  4: 0x1010 mul  x6,  x8,  x8
  0x032903b3, --  5: 0x1014 mul  x7,  x18, x18
  0x00730a33, --  6: 0x1018 add  x20, x6,  x7
  0x41400a33, --  7: 0x101c sub  x20, x0,  x20
  0x054af663, --  8: 0x1020 bgeu x21, x20, +76 (-> 0x106c)
  0x02940333, --  9: 0x1024 mul  x6,  x8,  x9
  0x033903b3, -- 10: 0x1028 mul  x7,  x18, x19
  0x00730333, -- 11: 0x102c add  x6,  x6,  x7
  0x00131313, -- 12: 0x1030 slli x6,  x6,  1
  0x03434333, -- 13: 0x1034 div  x6,  x6,  x20
  0x006023b3, -- 14: 0x1038 slt  x7,  x0,  x6
  0x00730333, -- 15: 0x103c add  x6,  x6,  x7
  0x40135313, -- 16: 0x1040 srai x6,  x6,  1
  0x028303b3, -- 17: 0x1044 mul  x7,  x6,  x8
  0x00748e33, -- 18: 0x1048 add  x28, x9,  x7
  0x032303b3, -- 19: 0x104c mul  x7,  x6,  x18
  0x00798eb3, -- 20: 0x1050 add  x29, x19, x7
  0x00040493, -- 21: 0x1054 addi x9,  x8,  0
  0x00090993, -- 22: 0x1058 addi x19, x18, 0
  0x000e0413, -- 23: 0x105c addi x8,  x28, 0
  0x000e8913, -- 24: 0x1060 addi x18, x29, 0
  0x000a0a93, -- 25: 0x1064 addi x21, x20, 0
  0xfa9ff06f, -- 26: 0x1068 jal  x0,  -88 (-> 0x1010)
  0x0095b023, -- 27: 0x106c sd   x9,  0(x11)
  0x0135b423, -- 28: 0x1070 sd   x19, 8(x11)
  0x00100293, -- 29: 0x1074 addi x5,  x0,  1
  0x00000513, -- 30: 0x1078 addi x10, x0,  0
  0x00000073  -- 31: 0x107c ecall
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
  have hlt : DIMENSION_INPUT_BASE + offset < 2^64 := by
    unfold DIMENSION_INPUT_BASE; omega
  dsimp only [riscvDimensionInitial, MachineState.getMem, MachineState.setReg]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hout]
  rw [if_neg (by omega), if_neg (by omega)]

private theorem ofInt_neg_ult_iff {a b : Int} (ha1 : 1 ≤ a) (ha64 : a < 2^64)
    (hb1 : 1 ≤ b) (hb64 : b < 2^64) :
    (BitVec.ofInt 64 (-a)).ult (BitVec.ofInt 64 (-b)) = true ↔ b < a := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  have h1 : (-a) % (2^64 : Int) = 2^64 - a := by
    have : (-a) = (-1) * (2^64 : Int) + (2^64 - a) := by ring
    rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : (-b) % (2^64 : Int) = 2^64 - b := by
    have : (-b) = (-1) * (2^64 : Int) + (2^64 - b) := by ring
    rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hcast, h1, h2]
  omega

private theorem zero_ult_ofInt_neg {b : Int} (hb1 : 1 ≤ b) (hb64 : b < 2^64) :
    (0#64 : BitVec 64).ult (BitVec.ofInt 64 (-b)) = true := by
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofInt]
  have hcast : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
  have h2 : (-b) % (2^64 : Int) = 2^64 - b := by
    have : (-b) = (-1) * (2^64 : Int) + (2^64 - b) := by ring
    rw [this, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hcast, h2]
  change 0 < (2^64 - b).toNat
  omega

private theorem ofInt_sdiv_neg {a b : Int}
    (ha1 : -2^63 + 1 ≤ a) (ha2 : a < 2^63) (hb1 : 1 ≤ b) (hb2 : b < 2^63) :
    (BitVec.ofInt 64 a).sdiv (BitVec.ofInt 64 (-b)) = BitVec.ofInt 64 (-(a.tdiv b)) := by
  apply BitVec.eq_of_toInt_eq
  have ha_lo : -(2^63 : Int) ≤ a := by linarith
  have hb_lo : -(2^63 : Int) ≤ -b := by linarith
  have hb_hi : -b < 2^63 := by linarith
  have hta : (BitVec.ofInt 64 a).toInt = a := BitVec.toInt_ofInt_eq_self (by decide) ha_lo ha2
  have htb : (BitVec.ofInt 64 (-b)).toInt = -b := BitVec.toInt_ofInt_eq_self (by decide) hb_lo hb_hi
  have hq_lo : -(2^63 : Int) ≤ -(a.tdiv b) := by
    have hdiv := Int.mul_tdiv_add_tmod a b
    have hr : -b < a.tmod b := by
      by_cases h0 : 0 ≤ a
      · have := Int.tmod_nonneg (b := b) h0; omega
      · have := Int.tmod_lt_of_pos (-a) (by omega : 0 < b)
        rw [Int.neg_tmod] at this; omega
    nlinarith
  have hq_hi : -(a.tdiv b) < 2^63 := by
    have hdiv := Int.mul_tdiv_add_tmod a b
    have hr := Int.tmod_lt_of_pos a (by omega : 0 < b)
    nlinarith
  rw [BitVec.toInt_ofInt_eq_self (by decide) hq_lo hq_hi]
  have hne : BitVec.ofInt 64 a ≠ BitVec.intMin 64 := by
    intro h
    have := congrArg BitVec.toInt h
    rw [hta] at this
    have hmin : (BitVec.intMin 64).toInt = -(2^63 : Int) := by decide
    rw [hmin] at this; linarith
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inl hne), hta, htb, Int.tdiv_neg]

private theorem neg_roundAway_eq (dot nu : Int) :
    let m := -((2 * dot).tdiv nu)
    (m + if 0 < m then 1 else 0) / 2 = -roundAway dot nu := by
  unfold roundAway
  set t := (2 * dot).tdiv nu
  dsimp only
  omega

/-- Loop state invariant at PC `0x1010` (`loop` header):
`x8, x18` hold `gs.u`, `x9, x19` hold `gs.v`, `x21` holds `nvNeg` (`0` on round 0, `-nv` thereafter). -/
structure LoopState (gs : GState) (nvNeg : BitVec 64) (outBase : Nat) (s : State) : Prop where
  pc  : s.pc = 0x1010
  a1  : s.getReg .x11 = word outBase
  ux  : s.getReg .x8 = BitVec.ofInt 64 gs.u.x
  vx  : s.getReg .x9 = BitVec.ofInt 64 gs.v.x
  uy  : s.getReg .x18 = BitVec.ofInt 64 gs.u.y
  vy  : s.getReg .x19 = BitVec.ofInt 64 gs.v.y
  nv_ : s.getReg .x21 = nvNeg

/-- Step 1 (insns 4..7): compute `x20 = -(ux^2 + uy^2)` in 4 steps / 6 cycles. -/
private theorem step_neg_nu {regions : MemoryRegions} {s : State} {u : Vec2}
    (hpc : s.pc = 0x1010)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y) :
    ∃ s1, GuardedRunsLE regions image s s1 4 6 ∧
      s1.pc = 0x1020 ∧
      s1.getReg .x20 = BitVec.ofInt 64 (-u.norm) ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → r ≠ .x20 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.MUL .x6 .x8 .x8)
  let s2 := execInstrBr s1 (.MUL .x7 .x18 .x18)
  let s3 := execInstrBr s2 (.ADD .x20 .x6 .x7)
  let s4 := execInstrBr s3 (.SUB .x20 .x0 .x20)
  have pc1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x101c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1020 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 4 (.base (.MUL .x6 .x8 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 5 (.base (.MUL .x7 .x18 .x18)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 6 (.base (.ADD .x20 .x6 .x7)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 7 (.base (.SUB .x20 .x0 .x20)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, ?_, ?_⟩
  · change 0#64 - (s.getReg .x8 * s.getReg .x8 + s.getReg .x18 * s.getReg .x18) = _
    rw [hx8, hx18, ofInt_mul, ofInt_mul, ofInt_add,
      show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ofInt_sub]
    unfold Vec2.norm; congr 1; ring
  · intro reg h6 h7 h20
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7, h20]

/-- Step 2 (insns 9..11): compute `x6 = u · v` in 3 steps / 5 cycles. -/
private theorem step_dot {regions : MemoryRegions} {s : State} {u v : Vec2}
    (hpc : s.pc = 0x1024)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x)
    (hx9 : s.getReg .x9 = BitVec.ofInt 64 v.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y)
    (hx19 : s.getReg .x19 = BitVec.ofInt 64 v.y) :
    ∃ s1, GuardedRunsLE regions image s s1 3 5 ∧
      s1.pc = 0x1030 ∧
      s1.getReg .x6 = BitVec.ofInt 64 (u.dot v) ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.MUL .x6 .x8 .x9)
  let s2 := execInstrBr s1 (.MUL .x7 .x18 .x19)
  let s3 := execInstrBr s2 (.ADD .x6 .x6 .x7)
  have pc1 : s1.pc = 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x102c := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1030 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have r : GuardedRunsLE regions image s s3 3 5 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 9 (.base (.MUL .x6 .x8 .x9)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 10 (.base (.MUL .x7 .x18 .x19)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 11 (.base (.ADD .x6 .x6 .x7)) (by decide) pc2 rfl) rfl rfl)
  refine ⟨s3, r, pc3, ?_, ?_⟩
  · change s.getReg .x8 * s.getReg .x9 + s.getReg .x18 * s.getReg .x19 = _
    rw [hx8, hx9, hx18, hx19, ofInt_mul, ofInt_mul, ofInt_add]; rfl
  · intro reg h6 h7
    simp [s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7]

/-- Step 3 (insns 12..16): compute `x6 = -roundAway dot nu` (dividing by `-nu`) in 5 steps / 8 cycles. -/
private theorem step_q_neg {regions : MemoryRegions} {s : State} {dot nu : Int}
    (hpc : s.pc = 0x1030)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 dot)
    (hx20 : s.getReg .x20 = BitVec.ofInt 64 (-nu))
    (hdot : |2 * dot| < 2^36) (hnu1 : 1 ≤ nu) (hnu2 : nu < 2^35) :
    ∃ s1, GuardedRunsLE regions image s s1 5 8 ∧
      s1.pc = 0x1044 ∧
      s1.getReg .x6 = BitVec.ofInt 64 (-roundAway dot nu) ∧
      ∀ r, r ≠ .x6 → r ≠ .x7 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.SLLI .x6 .x6 1)
  let s2 := execInstrBr s1 (.DIV .x6 .x6 .x20)
  let s3 := execInstrBr s2 (.SLT .x7 .x0 .x6)
  let s4 := execInstrBr s3 (.ADD .x6 .x6 .x7)
  let s5 := execInstrBr s4 (.SRAI .x6 .x6 1)
  have pc1 : s1.pc = 0x1034 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1038 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x103c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1040 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1044 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have r : GuardedRunsLE regions image s s5 5 8 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 12 (.base (.SLLI .x6 .x6 1)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 13 (.base (.DIV .x6 .x6 .x20)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 14 (.base (.SLT .x7 .x0 .x6)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 15 (.base (.ADD .x6 .x6 .x7)) (by decide) pc3 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 16 (.base (.SRAI .x6 .x6 1)) (by decide) pc4 rfl) rfl rfl)
  set m := -((2 * dot).tdiv nu)
  have h2d_b : -2^63 + 1 ≤ 2 * dot ∧ 2 * dot < 2^63 := by
    have h36 : (2^36 : Int) < 2^63 - 1 := by norm_num
    rw [abs_lt] at hdot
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
    have h20 : s1.getReg .x20 = BitVec.ofInt 64 (-nu) := hx20
    have hnz : (BitVec.ofInt 64 (-nu) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have h1 := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at h1
      have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
      rw [h0] at h1; omega
    rw [h20, hnz, hs1_x6]
    exact ofInt_sdiv_neg h2d_b.1 h2d_b.2 hnu1 hnu_b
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
    rw [ofInt_srai1 hlo hhi, neg_roundAway_eq]
  · intro reg h6 h7
    simp [s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7]

/-- Step 4 (insns 17..20): compute `x28 = vx + (-q)*ux`, `x29 = vy + (-q)*uy` in 4 steps / 6 cycles. -/
private theorem step_add_neg {regions : MemoryRegions} {s : State} {u v : Vec2} {q : Int}
    (hpc : s.pc = 0x1044)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 (-q))
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x)
    (hx9 : s.getReg .x9 = BitVec.ofInt 64 v.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y)
    (hx19 : s.getReg .x19 = BitVec.ofInt 64 v.y) :
    ∃ s1, GuardedRunsLE regions image s s1 4 6 ∧
      s1.pc = 0x1054 ∧
      s1.getReg .x28 = BitVec.ofInt 64 (v.subMul q u).x ∧
      s1.getReg .x29 = BitVec.ofInt 64 (v.subMul q u).y ∧
      ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s1.getReg r = s.getReg r := by
  let s1 := execInstrBr s (.MUL .x7 .x6 .x8)
  let s2 := execInstrBr s1 (.ADD .x28 .x9 .x7)
  let s3 := execInstrBr s2 (.MUL .x7 .x6 .x18)
  let s4 := execInstrBr s3 (.ADD .x29 .x19 .x7)
  have pc1 : s1.pc = 0x1048 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x104c := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1050 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1054 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 17 (.base (.MUL .x7 .x6 .x8)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 18 (.base (.ADD .x28 .x9 .x7)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 19 (.base (.MUL .x7 .x6 .x18)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 20 (.base (.ADD .x29 .x19 .x7)) (by decide) pc3 rfl) rfl rfl)
  refine ⟨s4, r, pc4, ?_, ?_, ?_⟩
  · change s.getReg .x9 + s.getReg .x6 * s.getReg .x8 = _
    rw [hx9, hx6, hx8, ofInt_mul, ofInt_add]; unfold Vec2.subMul; congr 1; ring
  · change s.getReg .x19 + s.getReg .x6 * s.getReg .x18 = _
    rw [hx19, hx6, hx18, ofInt_mul, ofInt_add]; unfold Vec2.subMul; congr 1; ring
  · intro reg h7 h28 h29
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h29]

/-- Step 5 (insns 21..26): swap `(u, v, nvNeg) ← (v', u, -nu)` and jump to `0x1010` in 6 steps / 6 cycles. -/
private theorem step_swap {regions : MemoryRegions} {s : State} {u v' : Vec2} {nuNeg : BitVec 64} {outBase : Nat}
    (hpc : s.pc = 0x1054)
    (ha1 : s.getReg .x11 = word outBase)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 u.x)
    (hx18 : s.getReg .x18 = BitVec.ofInt 64 u.y)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 v'.x)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 v'.y)
    (hx20 : s.getReg .x20 = nuNeg) :
    ∃ s1, GuardedRunsLE regions image s s1 6 6 ∧
      LoopState ⟨v', u⟩ nuNeg outBase s1 := by
  let s1 := execInstrBr s (.ADDI .x9 .x8 0)
  let s2 := execInstrBr s1 (.ADDI .x19 .x18 0)
  let s3 := execInstrBr s2 (.ADDI .x8 .x28 0)
  let s4 := execInstrBr s3 (.ADDI .x18 .x29 0)
  let s5 := execInstrBr s4 (.ADDI .x21 .x20 0)
  let s6 := execInstrBr s5 (.JAL .x0 (-88))
  have pc1 : s1.pc = 0x1058 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x105c := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1060 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1064 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1068 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have pc6 : s6.pc = 0x1010 := by
    change s5.pc + signExtend21 (-88#21) = 0x1010
    rw [pc5]; rfl
  have r : GuardedRunsLE regions image s s6 6 6 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 21 (.base (.ADDI .x9 .x8 0)) (by decide) hpc rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 22 (.base (.ADDI .x19 .x18 0)) (by decide) pc1 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 23 (.base (.ADDI .x8 .x28 0)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 24 (.base (.ADDI .x18 .x29 0)) (by decide) pc3 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s4 25 (.base (.ADDI .x21 .x20 0)) (by decide) pc4 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s5 26 (.base (.JAL .x0 (-88))) (by decide) pc5 rfl) rfl rfl)
  refine ⟨s6, r, pc6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC] using ha1
  · simpa [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12] using hx28
  · simpa [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12] using hx8
  · simpa [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12] using hx29
  · simpa [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12] using hx18
  · simpa [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12] using hx20

/-- Exit sequence (insns 27..30): store `(x9, x19)` to `output[0..1]`, set `x5=1, x10=0`, reach `ecall` at `0x107c`. -/
private theorem step_exit {regions : MemoryRegions} {s : State} {outBase : Nat} {w0 w1 : BitVec 64}
    (hpc : s.pc = 0x106c)
    (ha1 : s.getReg .x11 = word outBase)
    (hx9 : s.getReg .x9 = w0)
    (hx19 : s.getReg .x19 = w1)
    (halign : outBase % 8 = 0)
    (hhi : outBase + 16 ≤ MEMORY_BYTES)
    (hp0 : regions.permits image (word outBase).toNat 8 true = true)
    (hp1 : regions.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ fin, GuardedRunsLE regions image s fin 4 4 ∧
      fin.pc = 0x107c ∧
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
  have pc1 : s1.pc = 0x1070 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1074 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x1078 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x107c := by change s3.pc + 4 = _; rw [pc3]; rfl
  have r : GuardedRunsLE regions image s s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_code image s 27 (.base (.SD .x11 .x9 0)) (by decide) hpc rfl)
      (by change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hp0)
      (by change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = some s1
          rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 28 (.base (.SD .x11 .x19 8)) (by decide) pc1 rfl)
      (by change regions.permits image (s1.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hp1)
      (by change (if accessValid (s1.getReg .x11 + 8#64) 8 then some s2 else none) = some s2
          rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s2 29 (.base (.ADDI .x5 .x0 1)) (by decide) pc2 rfl) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s3 30 (.base (.ADDI .x10 .x0 0)) (by decide) pc3 rfl) rfl rfl)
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

/-- Entry loads (insns 0..3): load `(vx, ux, vy, uy)` into `(x9, x8, x19, x18)` in 4 steps / 4 cycles. -/
private theorem step_loads {regs : MemoryRegions} {s0 : State} {vx ux vy uy : Int} {outBase : Nat}
    (hpc : s0.pc = 0x1000)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word outBase)
    (hx21 : s0.getReg .x21 = 0#64)
    (hm0 : s0.getMem (word DIMENSION_INPUT_BASE + 8#64) = BitVec.ofInt 64 vx)
    (hm1 : s0.getMem (word DIMENSION_INPUT_BASE + 16#64) = BitVec.ofInt 64 ux)
    (hm2 : s0.getMem (word DIMENSION_INPUT_BASE + 24#64) = BitVec.ofInt 64 vy)
    (hm3 : s0.getMem (word DIMENSION_INPUT_BASE + 32#64) = BitVec.ofInt 64 uy)
    (hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true)
    (hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true)
    (hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true)
    (hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true) :
    ∃ s4, GuardedRunsLE regs image s0 s4 4 4 ∧
      LoopState ⟨⟨ux, uy⟩, ⟨vx, vy⟩⟩ 0#64 outBase s4 := by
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
  refine ⟨s4, r, pc4, ha1, ?_, ?_, ?_, ?_, hx21⟩
  · change s0.getMem (s0.getReg .x10 + 16#64) = _; rw [ha0, hm1]
  · change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0, hm0]
  · change s0.getMem (s0.getReg .x10 + 32#64) = _; rw [ha0, hm3]
  · change s0.getMem (s0.getReg .x10 + 24#64) = _; rw [ha0, hm2]

/-- One nonterminal iteration of the 32-instruction loop (23 steps / 32 cycles),
assuming `nvNeg.ult (BitVec.ofInt 64 (-gs.u.norm)) = true`. -/
private theorem loop_step_cont {regions : MemoryRegions} {gs : GState} {nvNeg : BitVec 64}
    {outBase : Nat} {s : State}
    (hs : LoopState gs nvNeg outBase s)
    (hnu1 : 1 ≤ gs.u.norm) (hu : gs.u.norm < 2^35) (hv : gs.v.norm < 2^35)
    (hult : nvNeg.ult (BitVec.ofInt 64 (-gs.u.norm)) = true) :
    ∃ s', GuardedRunsLE regions image s s' 23 32 ∧
      LoopState gs.next (BitVec.ofInt 64 (-gs.u.norm)) outBase s' := by
  obtain ⟨s1, r1, pc1, hx20_1, hreg1⟩ := step_neg_nu hs.pc hs.ux hs.uy
  have hs1_a1 : s1.getReg .x11 = word outBase := by rw [hreg1 .x11 (by decide) (by decide) (by decide)]; exact hs.a1
  have hs1_x8 : s1.getReg .x8 = BitVec.ofInt 64 gs.u.x := by rw [hreg1 .x8 (by decide) (by decide) (by decide)]; exact hs.ux
  have hs1_x9 : s1.getReg .x9 = BitVec.ofInt 64 gs.v.x := by rw [hreg1 .x9 (by decide) (by decide) (by decide)]; exact hs.vx
  have hs1_x18 : s1.getReg .x18 = BitVec.ofInt 64 gs.u.y := by rw [hreg1 .x18 (by decide) (by decide) (by decide)]; exact hs.uy
  have hs1_x19 : s1.getReg .x19 = BitVec.ofInt 64 gs.v.y := by rw [hreg1 .x19 (by decide) (by decide) (by decide)]; exact hs.vy
  have hs1_x21 : s1.getReg .x21 = nvNeg := by rw [hreg1 .x21 (by decide) (by decide) (by decide)]; exact hs.nv_
  let s2 := execInstrBr s1 (.BGEU .x21 .x20 76)
  have r12 : GuardedRunsLE regions image s s2 5 7 :=
    r1.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 8 (.base (.BGEU .x21 .x20 76)) (by decide) pc1 rfl) rfl rfl)
  have hbr : (s1.getReg .x21).ult (s1.getReg .x20) = true := by rw [hs1_x21, hx20_1]; exact hult
  have pc2 : s2.pc = 0x1024 := by
    dsimp [s2, execInstrBr]
    rw [if_neg (by simp [hbr]), MachineState.setPC, pc1]; rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    dsimp [s2, execInstrBr]; split <;> simp
  obtain ⟨s3, r3, pc3, hx6_3, hreg3⟩ := step_dot pc2
    (by rw [hs2_reg]; exact hs1_x8) (by rw [hs2_reg]; exact hs1_x9)
    (by rw [hs2_reg]; exact hs1_x18) (by rw [hs2_reg]; exact hs1_x19)
  have hdot_b : |2 * gs.u.dot gs.v| < 2^36 := by
    have hlag := Vec2.lagrange gs.u gs.v
    have hdet2 : 0 ≤ (gs.u.det gs.v)^2 := sq_nonneg _
    have hmul : gs.u.norm * gs.v.norm < (2^35 : Int) * 2^35 := by nlinarith [gs.v.norm_nonneg]
    have hsq : (2 * gs.u.dot gs.v)^2 < (2^36 : Int)^2 := by
      have : (2^35 : Int) * 2^35 * 4 = (2^36)^2 := by norm_num
      nlinarith
    have habs_sq : |2 * gs.u.dot gs.v|^2 < (2^36 : Int)^2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (2 * gs.u.dot gs.v)]
  have hs3_x20 : s3.getReg .x20 = BitVec.ofInt 64 (-gs.u.norm) := by
    rw [hreg3 .x20 (by decide) (by decide), hs2_reg]; exact hx20_1
  obtain ⟨s4, r4, pc4, hx6_4, hreg4⟩ := step_q_neg pc3 hx6_3 hs3_x20 hdot_b hnu1 hu
  obtain ⟨s5, r5, pc5, hx28_5, hx29_5, hreg5⟩ := step_add_neg pc4 hx6_4
    (by rw [hreg4 .x8 (by decide) (by decide), hreg3 .x8 (by decide) (by decide), hs2_reg]; exact hs1_x8)
    (by rw [hreg4 .x9 (by decide) (by decide), hreg3 .x9 (by decide) (by decide), hs2_reg]; exact hs1_x9)
    (by rw [hreg4 .x18 (by decide) (by decide), hreg3 .x18 (by decide) (by decide), hs2_reg]; exact hs1_x18)
    (by rw [hreg4 .x19 (by decide) (by decide), hreg3 .x19 (by decide) (by decide), hs2_reg]; exact hs1_x19)
  obtain ⟨s6, r6, hls6⟩ := step_swap (nuNeg := BitVec.ofInt 64 (-gs.u.norm)) pc5
    (by rw [hreg5 .x11 (by decide) (by decide) (by decide), hreg4 .x11 (by decide) (by decide),
            hreg3 .x11 (by decide) (by decide), hs2_reg]; exact hs1_a1)
    (by rw [hreg5 .x8 (by decide) (by decide) (by decide), hreg4 .x8 (by decide) (by decide),
            hreg3 .x8 (by decide) (by decide), hs2_reg]; exact hs1_x8)
    (by rw [hreg5 .x18 (by decide) (by decide) (by decide), hreg4 .x18 (by decide) (by decide),
            hreg3 .x18 (by decide) (by decide), hs2_reg]; exact hs1_x18)
    hx28_5 hx29_5
    (by rw [hreg5 .x20 (by decide) (by decide) (by decide), hreg4 .x20 (by decide) (by decide)]; exact hs3_x20)
  exact ⟨s6, r12.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6, hls6⟩

/-- Terminal header check (insns 4..8, 5 steps / 7 cycles): when `¬ nvNeg.ult (-gs.u.norm)`, jump to `exit` (`0x106c`). -/
private theorem loop_step_exit {regions : MemoryRegions} {gs : GState} {nvNeg : BitVec 64}
    {outBase : Nat} {s : State}
    (hs : LoopState gs nvNeg outBase s)
    (hnot : ¬ nvNeg.ult (BitVec.ofInt 64 (-gs.u.norm)) = true) :
    ∃ s2, GuardedRunsLE regions image s s2 5 7 ∧
      s2.pc = 0x106c ∧
      s2.getReg .x11 = word outBase ∧
      s2.getReg .x9 = BitVec.ofInt 64 gs.v.x ∧
      s2.getReg .x19 = BitVec.ofInt 64 gs.v.y := by
  obtain ⟨s1, r1, pc1, hx20_1, hreg1⟩ := step_neg_nu hs.pc hs.ux hs.uy
  have hs1_a1 : s1.getReg .x11 = word outBase := by rw [hreg1 .x11 (by decide) (by decide) (by decide)]; exact hs.a1
  have hs1_x9 : s1.getReg .x9 = BitVec.ofInt 64 gs.v.x := by rw [hreg1 .x9 (by decide) (by decide) (by decide)]; exact hs.vx
  have hs1_x19 : s1.getReg .x19 = BitVec.ofInt 64 gs.v.y := by rw [hreg1 .x19 (by decide) (by decide) (by decide)]; exact hs.vy
  have hs1_x21 : s1.getReg .x21 = nvNeg := by rw [hreg1 .x21 (by decide) (by decide) (by decide)]; exact hs.nv_
  let s2 := execInstrBr s1 (.BGEU .x21 .x20 76)
  have r12 : GuardedRunsLE regions image s s2 5 7 :=
    r1.thenDo (GuardedRunsLE.ordinary (fetch_of_code image s1 8 (.base (.BGEU .x21 .x20 76)) (by decide) pc1 rfl) rfl rfl)
  have hbr : ¬ (s1.getReg .x21).ult (s1.getReg .x20) = true := by rw [hs1_x21, hx20_1]; exact hnot
  have pc2 : s2.pc = 0x106c := by
    dsimp [s2, execInstrBr]
    rw [if_pos hbr, MachineState.setPC, pc1]; rfl
  have hs2_reg : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    dsimp [s2, execInstrBr]; split <;> simp
  exact ⟨s2, r12, pc2, by rw [hs2_reg]; exact hs1_a1,
    by rw [hs2_reg]; exact hs1_x9, by rw [hs2_reg]; exact hs1_x19⟩

/-- Compose `m` iterations starting from `iterState gs0 1` (after iteration 0). -/
private theorem loop_rounds_after0 {regions : MemoryRegions} {gs0 : GState} {outBase : Nat} {s1 : State}
    (hdet : gs0.u.det gs0.v ≠ 0)
    (hu1 : (iterState gs0 1).u.norm < 2^35) (hv1 : (iterState gs0 1).v.norm < 2^35)
    (hs1 : LoopState (iterState gs0 1) (BitVec.ofInt 64 (-gs0.u.norm)) outBase s1) :
    ∀ m, (∀ i < m, ¬ (iterState gs0 i).done) →
      ∃ st, GuardedRunsLE regions image s1 st (23 * m) (32 * m) ∧
        LoopState (iterState gs0 (m + 1)) (BitVec.ofInt 64 (-(iterState gs0 m).u.norm)) outBase st ∧
        (iterState gs0 (m + 1)).u.norm < 2^35 ∧ (iterState gs0 (m + 1)).v.norm < 2^35 := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨s1, GuardedRunsLE.zero regions image s1, hs1, hu1, hv1⟩
  | succ m ih =>
    intro hnd
    obtain ⟨sm, rm, hlsm, hum, hvm⟩ := ih (fun i hi => hnd i (by omega))
    have hnu1 : 1 ≤ (iterState gs0 (m + 1)).u.norm := iterState_u_norm_pos hdet (m + 1)
    have hnu_m1 : 1 ≤ (iterState gs0 m).u.norm := iterState_u_norm_pos hdet m
    have hlt : (iterState gs0 (m + 1)).u.norm < (iterState gs0 m).u.norm := not_le.mp (hnd m (by omega))
    have hvm_eq : (iterState gs0 (m + 1)).v.norm = (iterState gs0 m).u.norm := rfl
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult : (BitVec.ofInt 64 (-(iterState gs0 m).u.norm)).ult
        (BitVec.ofInt 64 (-(iterState gs0 (m + 1)).u.norm)) = true :=
      (ofInt_neg_ult_iff hnu_m1 (by linarith) hnu1 (by linarith)).mpr hlt
    obtain ⟨sm1, rstep, hlsm1⟩ := loop_step_cont hlsm hnu1 hum hvm hult
    have hnext_u : (iterState gs0 (m + 2)).u.norm < 2^35 := by
      have hle := norm_subMul_le (iterState gs0 (m + 1)).u (iterState gs0 (m + 1)).v (by omega)
      change ((iterState gs0 (m + 1)).vNext).norm < 2^35
      dsimp only [GState.vNext, GState.q] at hle ⊢
      linarith
    have hnext_v : (iterState gs0 (m + 2)).v.norm < 2^35 := hum
    exact ⟨sm1, (rm.thenDo rstep).weaken (by omega) (by omega), hlsm1, hnext_u, hnext_v⟩

/-- `k = 1` certificate run (`p ∈ {1, 2}`, 16 cycles ≤ 496, `S = 3584`). -/
theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    let W := 496
    let S := 3584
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
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 87967528 81863009 = _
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
  have hmem0 : s0.getMem (word DIMENSION_INPUT_BASE + 8#64) = BitVec.ofInt 64 (basis 0 0) :=
    initial_entry_k1 hp image basis S 87967528 81863009
  have hmem1 : s0.getMem (word DIMENSION_INPUT_BASE + 16#64) = BitVec.ofInt 64 0 :=
    initial_zero_above_input_k1 hp basis S 87967528 81863009 16 (Or.inl rfl) hdata
  have hmem2 : s0.getMem (word DIMENSION_INPUT_BASE + 24#64) = BitVec.ofInt 64 0 :=
    initial_zero_above_input_k1 hp basis S 87967528 81863009 24 (Or.inr (Or.inl rfl)) hdata
  have hmem3 : s0.getMem (word DIMENSION_INPUT_BASE + 32#64) = BitVec.ofInt 64 0 :=
    initial_zero_above_input_k1 hp basis S 87967528 81863009 32 (Or.inr (Or.inr rfl)) hdata
  have ha1_0 : s0.getReg .x11 = word 0x200010 := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]
  obtain ⟨s4, r_loads, hls⟩ := step_loads (regs := regs) rfl rfl ha1_0 rfl
    hmem0 hmem1 hmem2 hmem3 hld0 hld1 hld2 hld3
  -- At k=1, u = (0, 0), u.norm = 0, so bgeu 0#64 0#64 exits immediately!
  have hnot : ¬ (0#64 : BitVec 64).ult (BitVec.ofInt 64 (-(⟨0, 0⟩ : Vec2).norm)) = true := by
    decide
  obtain ⟨sterm, rterm, tpc, ta1, tx9, tx19⟩ := loop_step_exit hls hnot
  obtain ⟨fin, rexit, fpc, fx5, fx10, fm0, _⟩ := step_exit tpc ta1 tx9 tx19
    (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  obtain ⟨hexit, hstate, hcyc⟩ := (r_loads.thenDo rterm |>.thenDo rexit).halt_success (fuel := W)
    (fetch_of_code image fin 31 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hdec : riscvDimensionOutput p 1 87967528 81863009 (execute image W s0 (some regs)).state =
      fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
      hout, hstate]
    rw [fm0]
    have h0 := hfit 0 0
    exact BitVec.toInt_ofInt_eq_self (by decide) (by dsimp only; omega) (by dsimp only; omega)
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

/-- `k = 2`, `p = 2` certificate run (`W = 496` cycles, `S = 3584` bits). -/
theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 496
    let S := 3584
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
      Image.byteSize, image, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  set s0 := riscvDimensionInitial 2 image basis S 87967528 81863009
  set regs := dimensionRegions 2 2 image S 87967528 81863009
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
  let gs0 : GState := ⟨⟨basis 0 1, basis 1 1⟩, ⟨basis 0 0, basis 1 0⟩⟩
  have hmem0 : s0.getMem (word DIMENSION_INPUT_BASE + 8#64) = BitVec.ofInt 64 (basis 0 0) :=
    initial_entry_k2 image basis S 87967528 81863009 0 0
  have hmem1 : s0.getMem (word DIMENSION_INPUT_BASE + 16#64) = BitVec.ofInt 64 (basis 0 1) :=
    initial_entry_k2 image basis S 87967528 81863009 0 1
  have hmem2 : s0.getMem (word DIMENSION_INPUT_BASE + 24#64) = BitVec.ofInt 64 (basis 1 0) :=
    initial_entry_k2 image basis S 87967528 81863009 1 0
  have hmem3 : s0.getMem (word DIMENSION_INPUT_BASE + 32#64) = BitVec.ofInt 64 (basis 1 1) :=
    initial_entry_k2 image basis S 87967528 81863009 1 1
  obtain ⟨s4, r_entry, hls0⟩ := step_loads (regs := regs) rfl rfl ha1_0 rfl
    hmem0 hmem1 hmem2 hmem3 hld0 hld1 hld2 hld3
  have hdet0 : gs0.u.det gs0.v ≠ 0 := by
    have hd : gs0.u.det gs0.v = -basis.det := by simp only [gs0, Vec2.det, Matrix.det_fin_two]; ring
    rw [hd]; exact neg_ne_zero.mpr hdet
  have hnorm_lt : ∀ j : Fin 2, (basis 0 j)^2 + (basis 1 j)^2 < 2^35 := fun j => by
    have h0 := hfit 0 j; have h1 := hfit 1 j
    have ha0 : |basis 0 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have ha1 : |basis 1 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have hs0 : (basis 0 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have hs1 : (basis 1 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    have hlim : 2 * (131071 : Int)^2 < 2^35 := by norm_num
    linarith
  have hu0 : gs0.u.norm < 2^35 := hnorm_lt 1
  have hv0 : gs0.v.norm < 2^35 := hnorm_lt 0
  have hnu0_pos : 1 ≤ gs0.u.norm := iterState_u_norm_pos hdet0 0
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult0 : (0#64 : BitVec 64).ult (BitVec.ofInt 64 (-gs0.u.norm)) = true :=
    zero_ult_ofInt_neg hnu0_pos (by linarith)
  obtain ⟨s_after0, r_round0, hls1⟩ := loop_step_cont hls0 hnu0_pos hu0 hv0 hult0
  have hu1 : (iterState gs0 1).u.norm < 2^35 := by
    have hle := norm_subMul_le gs0.u gs0.v (by omega)
    change gs0.vNext.norm < 2^35
    dsimp only [GState.vNext, GState.q] at hle ⊢
    linarith
  obtain ⟨r, hr15, hdone, hprev_nd⟩ := terminates_lt_15 hdet0 hu0
  obtain ⟨sr1, rloop, hlsr1, hur1, hvr1⟩ := loop_rounds_after0 hdet0 hu1 hu0 hls1 r hprev_nd
  have hvr1' : (iterState gs0 r).u.norm < 2^35 := hvr1
  have hnu_r1 : 1 ≤ (iterState gs0 r).u.norm := iterState_u_norm_pos hdet0 r
  have hnu_r1_next : 1 ≤ (iterState gs0 (r + 1)).u.norm := iterState_u_norm_pos hdet0 (r + 1)
  have hnot_done : ¬ (BitVec.ofInt 64 (-(iterState gs0 r).u.norm)).ult
      (BitVec.ofInt 64 (-(iterState gs0 (r + 1)).u.norm)) = true := by
    rw [ofInt_neg_ult_iff hnu_r1 (by linarith) hnu_r1_next (by linarith)]
    exact not_lt.mpr hdone
  obtain ⟨sterm, rterm, tpc, ta1, tx9, tx19⟩ := loop_step_exit hlsr1 hnot_done
  obtain ⟨fin, rexit, fpc, fx5, fx10, fm0, fm1⟩ := step_exit tpc ta1 tx9 tx19
    (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htotal := r_entry.thenDo r_round0 |>.thenDo rloop |>.thenDo rterm |>.thenDo rexit
  obtain ⟨hexit, hstate, hcyc⟩ := htotal.halt_success (fuel := W)
    (fetch_of_code image fin 31 (.base .ECALL) (by decide) fpc rfl) fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  set u := (iterState gs0 r).u
  set v' := (iterState gs0 r).vNext
  have hur : u.norm < 2^35 := hvr1
  have hnur1 : 1 ≤ u.norm := hnu_r1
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
    have h3 : gs0.u.det gs0.v = -basis.det := by simp only [gs0, Vec2.det, Matrix.det_fin_two]; ring
    rw [h1, h2, h3, abs_neg]
  have hlat : InLattice basis (fun i => match i with | ⟨0, _⟩ => u.x | ⟨1, _⟩ => u.y) := by
    have hboth : ∀ k, InLattice basis (fun i => match i with | ⟨0, _⟩ => (iterState gs0 k).u.x | ⟨1, _⟩ => (iterState gs0 k).u.y) ∧
        InLattice basis (fun i => match i with | ⟨0, _⟩ => (iterState gs0 k).v.x | ⟨1, _⟩ => (iterState gs0 k).v.y) := by
      intro k
      induction k with
      | zero =>
        constructor
        · refine ⟨fun j => match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1, fun i => ?_⟩
          fin_cases i <;> simp [iterState, gs0]
        · refine ⟨fun j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0, fun i => ?_⟩
          fin_cases i <;> simp [iterState, gs0]
      | succ k ih =>
        obtain ⟨⟨cu, hcu⟩, ⟨cv, hcv⟩⟩ := ih
        refine ⟨⟨fun j => cv j - (iterState gs0 k).q * cu j, fun i => ?_⟩, ⟨cu, hcu⟩⟩
        have h1 := hcu i; have h2 := hcv i
        fin_cases i <;>
          (simp only [iterState, GState.next, GState.vNext, Vec2.subMul, Fin.sum_univ_two] at h1 h2 ⊢;
           rw [h1, h2]; ring)
    exact (hboth r).1
  have hred : |2 * u.dot v'| ≤ u.norm := by
    change |2 * u.dot ((iterState gs0 r).v.subMul (roundAway (u.dot (iterState gs0 r).v) u.norm) u)| ≤ u.norm
    rw [Vec2.dot_subMul]
    exact roundAway_rem_bound hnur1
  exact reduced_short basis u v' hdet_eq hdet hlat hdone hred

end HermiteSVP.Gauss32
