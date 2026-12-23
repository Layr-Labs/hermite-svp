import Submission.Input
import Submission.FirstColumn

namespace HermiteSVP.CenteredMod2D

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter RiscvChallenge

/-- 29-instruction loop-free RV64IM centered-modulo Cramer selector for `dim-2`. -/
def image : Image := ⟨[
  0x00853303, --  0: ld   x6, 8(a0)
  0x06081063, --  1: bne  a6, x0, +96     (to 25: store_a)
  0x02053383, --  2: ld   x7, 32(a0)
  0x01053e03, --  3: ld   x28, 16(a0)
  0x01853e83, --  4: ld   x29, 24(a0)
  0x027303b3, --  5: mul  x7, x6, x7
  0x03de0e33, --  6: mul  x28, x28, x29
  0x41c383b3, --  7: sub  x7, x7, x28
  0x0003d463, --  8: bge  x7, x0, +8      (to 10: det_pos)
  0x407003b3, --  9: sub  x7, x0, x7
  0x0123df13, -- 10: srli x30, x7, 18
  0x020f1a63, -- 11: bne  x30, x0, +52    (to 24: store_ab)
  0x0013df13, -- 12: srli x30, x7, 1
  0x01139f93, -- 13: slli x31, x7, 17
  0x01ef8fb3, -- 14: add  x31, x31, x30
  0x01f30333, -- 15: add  x6, x6, x31
  0x02737333, -- 16: remu x6, x6, x7
  0x41e30333, -- 17: sub  x6, x6, x30
  0x01fe8eb3, -- 18: add  x29, x29, x31
  0x027efeb3, -- 19: remu x29, x29, x7
  0x41ee8eb3, -- 20: sub  x29, x29, x30
  0x01d36fb3, -- 21: or   x31, x6, x29
  0x000f9463, -- 22: bne  x31, x0, +8     (to 24: store_ab)
  0x00038313, -- 23: addi x6, x7, 0
  0x01d5b423, -- 24: sd   x29, 8(a1)
  0x0065b023, -- 25: sd   x6, 0(a1)
  0x00100293, -- 26: addi x5, x0, 1
  0x00000513, -- 27: addi x10, x0, 0
  0x00000073  -- 28: ecall
], []⟩

abbrev spaceBits : Nat := 3488

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem ofInt_sub (x y : Int) :
    BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- `k = 1` execution proof (`p ∈ {1, 2}`): takes 6 instructions / 6 cycles. -/
theorem run_dim1 {p W : Nat} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (enough : 6 ≤ W)
    (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p 1 image spaceBits gn gd
    let result := execute image W (riscvDimensionInitial p image basis spaceBits gn gd) (some regions)
    result.exit = .success ∧
      riscvDimensionOutput p 1 gn gd result.state = (fun _ => basis 0 0) ∧
      result.cycles ≤ W := by
  intro regions result
  set s0 := riscvDimensionInitial p image basis spaceBits gn gd
  have ha0 : s0.getReg .x10 = 0x200000#64 := rfl
  have ha1 : s0.getReg .x11 = 0x200010#64 := by
    dsimp [s0]; interval_cases p <;> rfl
  have ha6 : s0.getReg .x16 = 32#64 := by
    dsimp [s0]; interval_cases p <;> rfl
  have houtBase : riscvDimensionOutputBase p 1 = 0x200010 := by
    interval_cases p <;> decide
  have how : outputLimbs p gn gd = 1 := by
    interval_cases p <;> decide
  have hpermL : regions.permits image 0x200008 8 false = true := by
    dsimp [regions]; interval_cases p <;> decide
  have hpermS : regions.permits image 0x200010 8 true = true := by
    dsimp [regions]; interval_cases p <;> decide
  have hmem0 : s0.getMem 0x200008#64 = BitVec.ofInt 64 (basis 0 0) :=
    Starter.initial_entry image basis hp1 (by omega) spaceBits gn gd 0 0

  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.BNE .x16 .x0 96)
  let s3 := execInstrBr s2 (.SD .x11 .x6 0)
  let s4 := execInstrBr s3 (.ADDI .x5 .x0 1)
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)

  have pc0 : s0.pc = 0x1000#64 := rfl
  have pc1 : s1.pc = 0x1004#64 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have pc2 : s2.pc = 0x1064#64 := by
    have h16 : s1.getReg .x16 = 32#64 := ha6
    simp [s2, execInstrBr, h16, pc1, MachineState.setPC, signExtend13,
      show s1.getReg .x0 = 0#64 from rfl]
  have pc3 : s3.pc = 0x1068#64 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x106c#64 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1070#64 := by change s4.pc + 4 = _; rw [pc4]; rfl

  have hvalL : accessValid (0x200000#64 + 8#64) 8 = true := by decide
  have hvalS : accessValid (0x200010#64 + 0#64) 8 = true := by decide

  have st0 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true
      rw [ha0]; exact hpermL
    · change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = some s1
      rw [ha0, hvalL]; rfl
  have st1 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.BNE .x16 .x0 96)) (by decide) pc1 rfl) rfl rfl
  have hs2_a1 : s2.getReg .x11 = 0x200010#64 := by
    have : s2.getReg .x11 = s1.getReg .x11 := by dsimp [s2, execInstrBr]; split <;> simp
    rw [this]; exact ha1
  have hs2_x6 : s2.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by
    have : s2.getReg .x6 = s1.getReg .x6 := by dsimp [s2, execInstrBr]; split <;> simp
    rw [this]
    change s0.getMem (s0.getReg .x10 + 8#64) = _
    rw [ha0]; exact hmem0
  have st2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 25 (.base (.SD .x11 .x6 0)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs2_a1]; exact hpermS
    · change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = some s3
      rw [hs2_a1, hvalS]; rfl
  have st3 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 26 (.base (.ADDI .x5 .x0 1)) (by decide) pc3 rfl) rfl rfl
  have st4 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 27 (.base (.ADDI .x10 .x0 0)) (by decide) pc4 rfl) rfl rfl

  have chain := st0.thenDo st1 |>.thenDo st2 |>.thenDo st3 |>.thenDo st4
  have halted := chain.halt_success
    (fetch_of_code image s5 28 (.base .ECALL) (by decide) pc5 rfl) rfl rfl (W - 6)
  have hW : W = (1 + 1 + 1 + 1 + 1) + ((W - 6) + 1) := by omega
  have hmem5 : s5.getMem 0x200010#64 = BitVec.ofInt 64 (basis 0 0) := by
    change (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x6)).getMem 0x200010#64 = _
    rw [hs2_a1, hs2_x6, BitVec.add_zero, readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  have hb := input.2 0 0
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  rw [hbits] at hb
  have hdec : (s5.getMem 0x200010#64).toInt = basis 0 0 := by
    rw [hmem5]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  dsimp only [result]
  rw [hW, halted]
  refine ⟨rfl, ?_, by dsimp; omega⟩
  funext i
  fin_cases i
  simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
  exact hdec

/-- Shared epilogue at `0x1060` (instructions 24..28): stores `x29` to `8(a1)`, `x6` to `0(a1)`, and halts. -/
private theorem run_epilogue_2d {W steps cyc : Nat} {s0 s : State}
    (regions : MemoryRegions)
    (hperm0 : regions.permits image 0x200028 8 true = true)
    (hperm1 : regions.permits image 0x200030 8 true = true)
    (hpre : GuardedRuns regions image s0 s steps cyc)
    (hpc : s.pc = 0x1060#64)
    (ha1 : s.getReg .x11 = 0x200028#64)
    (v0 v1 : Int) (hv0 : |v0| ≤ 262143) (hv1 : |v1| ≤ 262143)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 v0)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 v1)
    (hsteps_le : steps ≤ cyc)
    (henough : cyc + 5 ≤ W) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧
      riscvDimensionOutput 2 2 gn gd res.state = ![v0, v1] ∧
      res.cycles ≤ W := by
  intro res
  let e1 := execInstrBr s (.SD .x11 .x29 8)
  let e2 := execInstrBr e1 (.SD .x11 .x6 0)
  let e3 := execInstrBr e2 (.ADDI .x5 .x0 1)
  let e4 := execInstrBr e3 (.ADDI .x10 .x0 0)
  have pce1 : e1.pc = 0x1064#64 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pce2 : e2.pc = 0x1068#64 := by change e1.pc + 4 = _; rw [pce1]; rfl
  have pce3 : e3.pc = 0x106c#64 := by change e2.pc + 4 = _; rw [pce2]; rfl
  have pce4 : e4.pc = 0x1070#64 := by change e3.pc + 4 = _; rw [pce3]; rfl

  have hvalS0 : accessValid (0x200028#64 + 0#64) 8 = true := by decide
  have hvalS1 : accessValid (0x200028#64 + 8#64) 8 = true := by decide

  have st24 : GuardedRuns regions image s e1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 24 (.base (.SD .x11 .x29 8)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [ha1]; exact hperm1
    · change (if accessValid (s.getReg .x11 + 8#64) 8 then some e1 else none) = some e1
      rw [ha1, hvalS1]; rfl
  have he1_a1 : e1.getReg .x11 = 0x200028#64 := ha1
  have st25 : GuardedRuns regions image e1 e2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image e1 25 (.base (.SD .x11 .x6 0)) (by decide) pce1 rfl)
    · change regions.permits image (e1.getReg .x11 + 0#64).toNat 8 true = true
      rw [he1_a1]; exact hperm0
    · change (if accessValid (e1.getReg .x11 + 0#64) 8 then some e2 else none) = some e2
      rw [he1_a1, hvalS0]; rfl
  have st26 : GuardedRuns regions image e2 e3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e2 26 (.base (.ADDI .x5 .x0 1)) (by decide) pce2 rfl) rfl rfl
  have st27 : GuardedRuns regions image e3 e4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e3 27 (.base (.ADDI .x10 .x0 0)) (by decide) pce3 rfl) rfl rfl

  have chain := hpre.thenDo st24 |>.thenDo st25 |>.thenDo st26 |>.thenDo st27
  have halted := chain.halt_success
    (fetch_of_code image e4 28 (.base .ECALL) (by decide) pce4 rfl) rfl rfl (W - (steps + 5))
  have hW : W = (steps + 1 + 1 + 1 + 1) + ((W - (steps + 5)) + 1) := by omega
  have how : outputLimbs 2 gn gd = 1 := by decide
  have houtBase : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  have heq0 : (0x200028#64 : Word) = 0x200028#64 + 0#64 := by decide
  have hne1 : (0x200030#64 : Word) ≠ 0x200028#64 + 0#64 := by decide
  have heq1 : (0x200030#64 : Word) = 0x200028#64 + 8#64 := by decide
  have hm0 : e4.getMem 0x200028#64 = BitVec.ofInt 64 v0 := by
    change ((s.setMem (s.getReg .x11 + 8#64) (s.getReg .x29)).setMem
      (s.getReg .x11 + 0#64) (s.getReg .x6)).getMem 0x200028#64 = _
    rw [ha1, hx6, hx29, readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h heq0).elim)]
  have hm1 : e4.getMem 0x200030#64 = BitVec.ofInt 64 v1 := by
    change ((s.setMem (s.getReg .x11 + 8#64) (s.getReg .x29)).setMem
      (s.getReg .x11 + 0#64) (s.getReg .x6)).getMem 0x200030#64 = _
    rw [ha1, hx6, hx29, readMem_writeMem, ite_eq_right_iff.mpr (fun h => (hne1 h).elim),
        readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h heq1).elim)]
  have hv0_b := abs_le.mp hv0
  have hv1_b := abs_le.mp hv1
  have hdec0 : (e4.getMem 0x200028#64).toInt = v0 := by
    rw [hm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have hdec1 : (e4.getMem 0x200030#64).toInt = v1 := by
    rw [hm1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  dsimp only [res]
  rw [hW, halted]
  refine ⟨rfl, ?_, by dsimp; omega⟩
  funext i
  fin_cases i
  · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
    exact hdec0
  · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
    exact hdec1

/-- BitVec evaluation of `((ofInt z + bias) %u A) - h = ofInt (centeredRem z A)`. -/
private theorem rv64_centeredRem_eq (z : Int) (A : Nat) (hA1 : 1 ≤ A) (hA2 : A ≤ 262143)
    (hz : |z| ≤ 131071) :
    let wA := BitVec.ofNat 64 A
    let wh := wA >>> 1
    let wbias := (wA <<< 17) + wh
    rv64_remu (BitVec.ofInt 64 z + wbias) wA - wh = BitVec.ofInt 64 (centeredRem z A) := by
  intro wA wh wbias
  have hz_b := abs_le.mp hz
  have hwh : wh = BitVec.ofNat 64 (A / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [wh, wA, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hsh : wA <<< 17 = BitVec.ofNat 64 (131072 * A) := by
    apply BitVec.eq_of_toNat_eq
    simp only [wA, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : A < 2^64), Nat.shiftLeft_eq]
    have hmul : A * 2^17 = 131072 * A := by ring
    rw [hmul, Nat.mod_eq_of_lt (by omega : 131072 * A < 2^64)]
  have hwbias : wbias = BitVec.ofNat 64 (biasNat A) := by
    dsimp [wbias, biasNat]
    rw [hsh, hwh, ← BitVec.ofNat_add]
  set num : Int := z + (biasNat A : Int)
  have hnum_nn : 0 ≤ num := by dsimp [num, biasNat]; omega
  have hsum : BitVec.ofInt 64 z + wbias = BitVec.ofNat 64 num.toNat := by
    rw [hwbias, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
        ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hnum_nn]
  have hwA_beq : (wA == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [wA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : A < 2^64),
      show (0#64).toNat = 0 from rfl] at this
    omega
  have hremu : rv64_remu (BitVec.ofNat 64 num.toNat) wA = BitVec.ofNat 64 (num.toNat % A) := by
    unfold rv64_remu
    rw [hwA_beq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hnum_lt : num.toNat < 2^64 := by dsimp [num, biasNat]; omega
    simp only [wA, BitVec.toNat_umod, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hnum_lt,
        Nat.mod_eq_of_lt (by omega : A < 2^64),
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega)) (by omega))]
  rw [hsum, hremu, hwh, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ofInt_sub]
  rfl

/-- Block 1 (instructions 0..4): loads the 2×2 basis into registers at `k = 2`. -/
private theorem step_loads_2d {s0 : State} (regions : MemoryRegions)
    (hpc : s0.pc = 0x1000#64)
    (ha0 : s0.getReg .x10 = 0x200000#64)
    (ha1 : s0.getReg .x11 = 0x200028#64)
    (ha6 : s0.getReg .x16 = 0#64)
    (hpermL0 : regions.permits image 0x200008 8 false = true)
    (hpermL1 : regions.permits image 0x200010 8 false = true)
    (hpermL2 : regions.permits image 0x200018 8 false = true)
    (hpermL3 : regions.permits image 0x200020 8 false = true)
    (a00 a01 a10 a11 : Int)
    (hm00 : s0.getMem 0x200008#64 = BitVec.ofInt 64 a00)
    (hm01 : s0.getMem 0x200010#64 = BitVec.ofInt 64 a01)
    (hm10 : s0.getMem 0x200018#64 = BitVec.ofInt 64 a10)
    (hm11 : s0.getMem 0x200020#64 = BitVec.ofInt 64 a11) :
    ∃ s5, GuardedRuns regions image s0 s5 5 5 ∧
      s5.pc = 0x1014#64 ∧
      s5.getReg .x11 = 0x200028#64 ∧
      s5.getReg .x6 = BitVec.ofInt 64 a00 ∧
      s5.getReg .x7 = BitVec.ofInt 64 a11 ∧
      s5.getReg .x28 = BitVec.ofInt 64 a01 ∧
      s5.getReg .x29 = BitVec.ofInt 64 a10 := by
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.BNE .x16 .x0 96)
  let s3 := execInstrBr s2 (.LD .x7 .x10 32)
  let s4 := execInstrBr s3 (.LD .x28 .x10 16)
  let s5 := execInstrBr s4 (.LD .x29 .x10 24)
  have pc1 : s1.pc = 0x1004#64 := by change s0.pc + 4 = _; rw [hpc]; rfl
  have pc2 : s2.pc = 0x1008#64 := by
    have h16 : s1.getReg .x16 = 0#64 := ha6
    simp [s2, execInstrBr, h16, pc1, MachineState.setPC, show s1.getReg .x0 = 0#64 from rfl]
  have pc3 : s3.pc = 0x100c#64 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x1010#64 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x1014#64 := by change s4.pc + 4 = _; rw [pc4]; rfl

  have hs2_reg (r : Reg) : s2.getReg r = s1.getReg r := by
    dsimp [s2, execInstrBr]; split <;> simp
  have hs2_mem : s2.mem = s0.mem := by dsimp [s2, s1, execInstrBr]; split <;> rfl
  have hs2_a0 : s2.getReg .x10 = 0x200000#64 := by rw [hs2_reg]; exact ha0

  have hv0 : accessValid (0x200000#64 + 8#64) 8 = true := by decide
  have hv1 : accessValid (0x200000#64 + 16#64) 8 = true := by decide
  have hv2 : accessValid (0x200000#64 + 24#64) 8 = true := by decide
  have hv3 : accessValid (0x200000#64 + 32#64) 8 = true := by decide

  have g0 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hpermL0
    · change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = some s1; rw [ha0, hv0]; rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.BNE .x16 .x0 96)) (by decide) pc1 rfl) rfl rfl
  have g2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.LD .x7 .x10 32)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + 32#64).toNat 8 false = true; rw [hs2_a0]; exact hpermL3
    · change (if accessValid (s2.getReg .x10 + 32#64) 8 then some s3 else none) = some s3; rw [hs2_a0, hv3]; rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x28 .x10 16)) (by decide) pc3 rfl)
    · change regions.permits image (s3.getReg .x10 + 16#64).toNat 8 false = true
      change regions.permits image (s2.getReg .x10 + 16#64).toNat 8 false = true; rw [hs2_a0]; exact hpermL1
    · change (if accessValid (s2.getReg .x10 + 16#64) 8 then some s4 else none) = some s4; rw [hs2_a0, hv1]; rfl
  have g4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x29 .x10 24)) (by decide) pc4 rfl)
    · change regions.permits image (s2.getReg .x10 + 24#64).toNat 8 false = true; rw [hs2_a0]; exact hpermL2
    · change (if accessValid (s2.getReg .x10 + 24#64) 8 then some s5 else none) = some s5; rw [hs2_a0, hv2]; rfl

  refine ⟨s5, g0.thenDo g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4, pc5, ?_, ?_, ?_, ?_, ?_⟩
  · change s2.getReg .x11 = _; rw [hs2_reg]; exact ha1
  · change s2.getReg .x6 = _; rw [hs2_reg]; change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0]; exact hm00
  · change s2.mem (s2.getReg .x10 + 32#64) = _; rw [hs2_a0, hs2_mem]; exact hm11
  · change s2.mem (s2.getReg .x10 + 16#64) = _; rw [hs2_a0, hs2_mem]; exact hm01
  · change s2.mem (s2.getReg .x10 + 24#64) = _; rw [hs2_a0, hs2_mem]; exact hm10

/-- Block 2 (instructions 5..7): computes `D = a00 * a11 - a01 * a10` in `x7`. -/
private theorem step_det_2d {s5 : State} (regions : MemoryRegions)
    (hpc : s5.pc = 0x1014#64)
    (a00 a01 a10 a11 : Int)
    (hx6 : s5.getReg .x6 = BitVec.ofInt 64 a00)
    (hx7 : s5.getReg .x7 = BitVec.ofInt 64 a11)
    (hx28 : s5.getReg .x28 = BitVec.ofInt 64 a01)
    (hx29 : s5.getReg .x29 = BitVec.ofInt 64 a10) :
    ∃ s8, GuardedRuns regions image s5 s8 3 5 ∧
      s8.pc = 0x1020#64 ∧
      s8.getReg .x11 = s5.getReg .x11 ∧
      s8.getReg .x6 = BitVec.ofInt 64 a00 ∧
      s8.getReg .x29 = BitVec.ofInt 64 a10 ∧
      s8.getReg .x7 = BitVec.ofInt 64 (a00 * a11 - a01 * a10) := by
  let s6 := execInstrBr s5 (.MUL .x7 .x6 .x7)
  let s7 := execInstrBr s6 (.MUL .x28 .x28 .x29)
  let s8 := execInstrBr s7 (.SUB .x7 .x7 .x28)
  have pc6 : s6.pc = 0x1018#64 := by change s5.pc + 4 = _; rw [hpc]; rfl
  have pc7 : s7.pc = 0x101c#64 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x1020#64 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have g5 : GuardedRuns regions image s5 s6 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.MUL .x7 .x6 .x7)) (by decide) hpc rfl) rfl rfl
  have g6 : GuardedRuns regions image s6 s7 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.MUL .x28 .x28 .x29)) (by decide) pc6 rfl) rfl rfl
  have g7 : GuardedRuns regions image s7 s8 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.SUB .x7 .x7 .x28)) (by decide) pc7 rfl) rfl rfl
  refine ⟨s8, g5.thenDo g6 |>.thenDo g7, pc8, rfl, hx6, hx29, ?_⟩
  change (s5.getReg .x6 * s5.getReg .x7) - (s5.getReg .x28 * s5.getReg .x29) = _
  rw [hx6, hx7, hx28, hx29, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ofInt_sub]

/-- Block 3a (instructions 12..17): computes `h`, `bias`, and `r0` in `x6`. -/
private theorem step_rem0_2d {s12 : State} (regions : MemoryRegions)
    (hpc : s12.pc = 0x1030#64)
    (a00 : Int) (ha00 : |a00| ≤ 131071)
    (A : Nat) (hA1 : 1 ≤ A) (hA2 : A ≤ 262143)
    (hx6 : s12.getReg .x6 = BitVec.ofInt 64 a00)
    (hx7 : s12.getReg .x7 = BitVec.ofNat 64 A) :
    ∃ s18, GuardedRuns regions image s12 s18 6 9 ∧
      s18.pc = 0x1048#64 ∧
      s18.getReg .x11 = s12.getReg .x11 ∧
      s18.getReg .x7 = BitVec.ofNat 64 A ∧
      s18.getReg .x29 = s12.getReg .x29 ∧
      s18.getReg .x30 = (BitVec.ofNat 64 A) >>> 1 ∧
      s18.getReg .x31 = ((BitVec.ofNat 64 A) <<< 17) + ((BitVec.ofNat 64 A) >>> 1) ∧
      s18.getReg .x6 = BitVec.ofInt 64 (centeredRem a00 A) := by
  let s13 := execInstrBr s12 (.SRLI .x30 .x7 1)
  let s14 := execInstrBr s13 (.SLLI .x31 .x7 17)
  let s15 := execInstrBr s14 (.ADD .x31 .x31 .x30)
  let s16 := execInstrBr s15 (.ADD .x6 .x6 .x31)
  let s17 := execInstrBr s16 (.REMU .x6 .x6 .x7)
  let s18 := execInstrBr s17 (.SUB .x6 .x6 .x30)
  have pc13 : s13.pc = 0x1034#64 := by change s12.pc + 4 = _; rw [hpc]; rfl
  have pc14 : s14.pc = 0x1038#64 := by change s13.pc + 4 = _; rw [pc13]; rfl
  have pc15 : s15.pc = 0x103c#64 := by change s14.pc + 4 = _; rw [pc14]; rfl
  have pc16 : s16.pc = 0x1040#64 := by change s15.pc + 4 = _; rw [pc15]; rfl
  have pc17 : s17.pc = 0x1044#64 := by change s16.pc + 4 = _; rw [pc16]; rfl
  have pc18 : s18.pc = 0x1048#64 := by change s17.pc + 4 = _; rw [pc17]; rfl
  have g12 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s12 12 (.base (.SRLI .x30 .x7 1)) (by decide) hpc rfl) rfl rfl
  have g13 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s13 13 (.base (.SLLI .x31 .x7 17)) (by decide) pc13 rfl) rfl rfl
  have g14 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s14 14 (.base (.ADD .x31 .x31 .x30)) (by decide) pc14 rfl) rfl rfl
  have g15 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s15 15 (.base (.ADD .x6 .x6 .x31)) (by decide) pc15 rfl) rfl rfl
  have g16 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s16 16 (.base (.REMU .x6 .x6 .x7)) (by decide) pc16 rfl) rfl rfl
  have g17 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s17 17 (.base (.SUB .x6 .x6 .x30)) (by decide) pc17 rfl) rfl rfl
  refine ⟨s18, g12.thenDo g13 |>.thenDo g14 |>.thenDo g15 |>.thenDo g16 |>.thenDo g17,
    pc18, rfl, hx7, rfl, ?_, ?_, ?_⟩
  · change s12.getReg .x7 >>> 1 = _; rw [hx7]
  · change (s12.getReg .x7 <<< 17) + (s12.getReg .x7 >>> 1) = _; rw [hx7]
  · change rv64_remu (s12.getReg .x6 + ((s12.getReg .x7 <<< 17) + (s12.getReg .x7 >>> 1)))
        (s12.getReg .x7) - (s12.getReg .x7 >>> 1) = _
    rw [hx6, hx7]
    exact rv64_centeredRem_eq a00 A hA1 hA2 ha00

/-- Block 3b (instructions 18..21): computes `r1` in `x29` and `r0 ||| r1` in `x31`. -/
private theorem step_rem1_2d {s18 : State} (regions : MemoryRegions)
    (hpc : s18.pc = 0x1048#64)
    (r0 a10 : Int) (ha10 : |a10| ≤ 131071)
    (A : Nat) (hA1 : 1 ≤ A) (hA2 : A ≤ 262143)
    (hx6 : s18.getReg .x6 = BitVec.ofInt 64 r0)
    (hx7 : s18.getReg .x7 = BitVec.ofNat 64 A)
    (hx29 : s18.getReg .x29 = BitVec.ofInt 64 a10)
    (hx30 : s18.getReg .x30 = (BitVec.ofNat 64 A) >>> 1)
    (hx31 : s18.getReg .x31 = ((BitVec.ofNat 64 A) <<< 17) + ((BitVec.ofNat 64 A) >>> 1)) :
    ∃ s22, GuardedRuns regions image s18 s22 4 7 ∧
      s22.pc = 0x1058#64 ∧
      s22.getReg .x11 = s18.getReg .x11 ∧
      s22.getReg .x7 = BitVec.ofNat 64 A ∧
      s22.getReg .x6 = BitVec.ofInt 64 r0 ∧
      s22.getReg .x29 = BitVec.ofInt 64 (centeredRem a10 A) ∧
      s22.getReg .x31 = BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 (centeredRem a10 A) := by
  let s19 := execInstrBr s18 (.ADD .x29 .x29 .x31)
  let s20 := execInstrBr s19 (.REMU .x29 .x29 .x7)
  let s21 := execInstrBr s20 (.SUB .x29 .x29 .x30)
  let s22 := execInstrBr s21 (.OR .x31 .x6 .x29)
  have pc19 : s19.pc = 0x104c#64 := by change s18.pc + 4 = _; rw [hpc]; rfl
  have pc20 : s20.pc = 0x1050#64 := by change s19.pc + 4 = _; rw [pc19]; rfl
  have pc21 : s21.pc = 0x1054#64 := by change s20.pc + 4 = _; rw [pc20]; rfl
  have pc22 : s22.pc = 0x1058#64 := by change s21.pc + 4 = _; rw [pc21]; rfl
  have g18 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s18 18 (.base (.ADD .x29 .x29 .x31)) (by decide) hpc rfl) rfl rfl
  have g19 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s19 19 (.base (.REMU .x29 .x29 .x7)) (by decide) pc19 rfl) rfl rfl
  have g20 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s20 20 (.base (.SUB .x29 .x29 .x30)) (by decide) pc20 rfl) rfl rfl
  have g21 := GuardedRuns.ordinary (regions := regions) (fetch_of_code image s21 21 (.base (.OR .x31 .x6 .x29)) (by decide) pc21 rfl) rfl rfl
  have hr1 : rv64_remu (s18.getReg .x29 + s18.getReg .x31) (s18.getReg .x7) - s18.getReg .x30 =
      BitVec.ofInt 64 (centeredRem a10 A) := by
    rw [hx29, hx31, hx7, hx30]
    exact rv64_centeredRem_eq a10 A hA1 hA2 ha10
  refine ⟨s22, g18.thenDo g19 |>.thenDo g20 |>.thenDo g21,
    pc22, rfl, hx7, hx6, hr1, ?_⟩
  change s18.getReg .x6 ||| (rv64_remu (s18.getReg .x29 + s18.getReg .x31) (s18.getReg .x7) - s18.getReg .x30) = _
  rw [hx6, hr1]

/-- `k = 2` execution + short-vector proof (`p = 2`): at most 37 cycles across all branches. -/
theorem run_dim2 {W : Nat} (enough : 37 ≤ W)
    (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let regions := dimensionRegions 2 2 image spaceBits gn gd
    let result := execute image W (riscvDimensionInitial 2 image basis spaceBits gn gd) (some regions)
    result.exit = .success ∧
      HermiteShortVector gn gd basis (riscvDimensionOutput 2 2 gn gd result.state) ∧
      result.cycles ≤ W := by
  intro regions result
  obtain ⟨hdet, hentries⟩ := input
  have ha00 : |basis 0 0| ≤ 131071 := by
    have h := hentries 0 0; rw [show riscvDimensionEntryBits 2 = 17 by decide] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha01 : |basis 0 1| ≤ 131071 := by
    have h := hentries 0 1; rw [show riscvDimensionEntryBits 2 = 17 by decide] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha10 : |basis 1 0| ≤ 131071 := by
    have h := hentries 1 0; rw [show riscvDimensionEntryBits 2 = 17 by decide] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha11 : |basis 1 1| ≤ 131071 := by
    have h := hentries 1 1; rw [show riscvDimensionEntryBits 2 = 17 by decide] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have h00_b := abs_le.mp ha00
  have h01_b := abs_le.mp ha01
  have h10_b := abs_le.mp ha10
  have h11_b := abs_le.mp ha11

  set s0 := riscvDimensionInitial 2 image basis spaceBits gn gd
  have hpermL0 : regions.permits image 0x200008 8 false = true := by dsimp [regions]; decide
  have hpermL1 : regions.permits image 0x200010 8 false = true := by dsimp [regions]; decide
  have hpermL2 : regions.permits image 0x200018 8 false = true := by dsimp [regions]; decide
  have hpermL3 : regions.permits image 0x200020 8 false = true := by dsimp [regions]; decide
  have hpermS0 : regions.permits image 0x200028 8 true = true := by dsimp [regions]; decide
  have hpermS1 : regions.permits image 0x200030 8 true = true := by dsimp [regions]; decide

  obtain ⟨s5, g05, pc5, hs5_a1, hs5_x6, hs5_x7, hs5_x28, hs5_x29⟩ :=
    step_loads_2d regions rfl rfl rfl rfl hpermL0 hpermL1 hpermL2 hpermL3
      (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 0 0)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 0 1)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 1 0)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 1 1)

  obtain ⟨s8, g58, pc8, hs8_a1', hs8_x6, hs8_x29, hs8_x7'⟩ :=
    step_det_2d regions pc5 (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)
      hs5_x6 hs5_x7 hs5_x28 hs5_x29
  have hs8_a1 : s8.getReg .x11 = 0x200028#64 := hs8_a1'.trans hs5_a1
  have hs8_x7 : s8.getReg .x7 = BitVec.ofInt 64 basis.det := by
    rw [Matrix.det_fin_two]; exact hs8_x7'
  have g08 : GuardedRuns regions image s0 s8 8 10 := g05.thenDo g58

  -- Instructions 8..9: A = basis.det.natAbs in x7 at pc = 0x1028
  set A : Nat := basis.det.natAbs
  have hA_pos : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)
  have hD_bd : (-34359214083 : Int) ≤ basis.det ∧ basis.det ≤ 34359214083 := by
    rw [Matrix.det_fin_two]; constructor <;> nlinarith
  have hA_lt : A < 2^36 := by
    have h1 : (A : Int) < 68719476736 := by
      dsimp [A]
      rcases Int.natAbs_eq basis.det with h | h <;> linarith [hD_bd.1, hD_bd.2]
    exact_mod_cast h1

  have habs_step : ∃ s10 st_a cyc_a,
      st_a ≤ cyc_a ∧ cyc_a ≤ 2 ∧
      GuardedRuns regions image s8 s10 st_a cyc_a ∧
      s10.pc = 0x1028#64 ∧
      s10.getReg .x11 = 0x200028#64 ∧
      s10.getReg .x6 = BitVec.ofInt 64 (basis 0 0) ∧
      s10.getReg .x29 = BitVec.ofInt 64 (basis 1 0) ∧
      s10.getReg .x7 = BitVec.ofNat 64 A := by
    let s9 := execInstrBr s8 (.BGE .x7 .x0 8)
    have g8 : GuardedRuns regions image s8 s9 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.BGE .x7 .x0 8)) (by decide) pc8 rfl) rfl rfl
    by_cases hD_nn : 0 ≤ basis.det
    · have hslt : (s8.getReg .x7).slt (s8.getReg .x0) = false := by
        rw [hs8_x7, show s8.getReg .x0 = 0#64 from rfl]
        unfold BitVec.slt
        rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega),
            show (0#64).toInt = 0 from rfl]
        simp [hD_nn]
      have pc9 : s9.pc = 0x1028#64 := by
        simp [s9, execInstrBr, hslt, pc8, MachineState.setPC, signExtend13]
      have reg_eq (r : Reg) : s9.getReg r = s8.getReg r := by
        dsimp [s9, execInstrBr]; split <;> simp
      refine ⟨s9, 1, 1, le_rfl, by omega, g8, pc9, ?_, ?_, ?_, ?_⟩
      · rw [reg_eq]; exact hs8_a1
      · rw [reg_eq]; exact hs8_x6
      · rw [reg_eq]; exact hs8_x29
      · rw [reg_eq, hs8_x7, ← BitVec.ofInt_natCast]
        congr 1; dsimp [A]; omega
    · have hslt : (s8.getReg .x7).slt (s8.getReg .x0) = true := by
        rw [hs8_x7, show s8.getReg .x0 = 0#64 from rfl]
        unfold BitVec.slt
        rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega),
            show (0#64).toInt = 0 from rfl]
        simp; omega
      have pc9 : s9.pc = 0x1024#64 := by
        simp [s9, execInstrBr, hslt, pc8, MachineState.setPC]
      have reg_eq (r : Reg) : s9.getReg r = s8.getReg r := by
        dsimp [s9, execInstrBr]; split <;> simp
      let s10 := execInstrBr s9 (.SUB .x7 .x0 .x7)
      have g9 : GuardedRuns regions image s9 s10 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.SUB .x7 .x0 .x7)) (by decide) pc9 rfl) rfl rfl
      have pc10 : s10.pc = 0x1028#64 := by change s9.pc + 4 = _; rw [pc9]; rfl
      refine ⟨s10, 2, 2, le_rfl, le_rfl, g8.thenDo g9, pc10, ?_, ?_, ?_, ?_⟩
      · change s9.getReg .x11 = _; rw [reg_eq]; exact hs8_a1
      · change s9.getReg .x6 = _; rw [reg_eq]; exact hs8_x6
      · change s9.getReg .x29 = _; rw [reg_eq]; exact hs8_x29
      · change s9.getReg .x0 - s9.getReg .x7 = _
        rw [show s9.getReg .x0 = BitVec.ofInt 64 0 from rfl, reg_eq, hs8_x7,
            ofInt_sub, ← BitVec.ofInt_natCast]
        congr 1; dsimp [A]; omega

  obtain ⟨s10, st_a, cyc_a, hst_a, hcyc_a, g_abs, pc10, hs10_a1, hs10_x6, hs10_x29, hs10_x7⟩ := habs_step

  -- Instructions 10..11: test A >> 18 != 0
  let s11 := execInstrBr s10 (.SRLI .x30 .x7 18)
  let s12 := execInstrBr s11 (.BNE .x30 .x0 52)
  have pc11 : s11.pc = 0x102c#64 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have g10 : GuardedRuns regions image s10 s11 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.SRLI .x30 .x7 18)) (by decide) pc10 rfl) rfl rfl
  have g11 : GuardedRuns regions image s11 s12 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.BNE .x30 .x0 52)) (by decide) pc11 rfl) rfl rfl
  have hs11_x30 : s11.getReg .x30 = BitVec.ofNat 64 (A / 262144) := by
    change (s10.getReg .x7) >>> 18 = _
    rw [hs10_x7]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : A < 2^64)]
    omega
  have hs12_reg (r : Reg) : s12.getReg r = s11.getReg r := by
    dsimp [s12, execInstrBr]; split <;> simp

  by_cases hA_big : 262144 ≤ A
  · have hne : (s11.getReg .x30 != s11.getReg .x0) = true := by
      rw [hs11_x30, show s11.getReg .x0 = 0#64 from rfl, bne_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : A / 262144 < 2^64),
        show (0#64).toNat = 0 from rfl] at this
      omega
    have pc12 : s12.pc = 0x1060#64 := by
      simp [s12, execInstrBr, hne, pc11, MachineState.setPC, signExtend13]
    have g_pre := g08.thenDo g_abs |>.thenDo g10 |>.thenDo g11
    obtain ⟨hok, hout, hcyc⟩ := run_epilogue_2d (W := W) regions hpermS0 hpermS1 g_pre pc12
      (by rw [hs12_reg]; exact hs10_a1)
      (basis 0 0) (basis 1 0) (by omega) (by omega)
      (by rw [hs12_reg]; exact hs10_x6)
      (by rw [hs12_reg]; exact hs10_x29)
      (by omega) (by omega)
    exact ⟨hok, hout ▸ dim2_large_det_short basis ⟨hdet, hentries⟩ hA_big, hcyc⟩
  · have hA_hi : A ≤ 262143 := by omega
    have hne : (s11.getReg .x30 != s11.getReg .x0) = false := by
      rw [hs11_x30, show s11.getReg .x0 = 0#64 from rfl, show A / 262144 = 0 by omega]
      decide
    have pc12 : s12.pc = 0x1030#64 := by
      simp [s12, execInstrBr, hne, pc11, MachineState.setPC]

    have hs12_x7 : s12.getReg .x7 = BitVec.ofNat 64 A := by rw [hs12_reg]; exact hs10_x7
    have hs12_x6 : s12.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by rw [hs12_reg]; exact hs10_x6
    have hs12_x29 : s12.getReg .x29 = BitVec.ofInt 64 (basis 1 0) := by rw [hs12_reg]; exact hs10_x29
    have hs12_a1 : s12.getReg .x11 = 0x200028#64 := by rw [hs12_reg]; exact hs10_a1

    obtain ⟨s18, g_r0, pc18, hs18_a1', hs18_x7, hs18_x29', hs18_x30, hs18_x31, hs18_x6⟩ :=
      step_rem0_2d regions pc12 (basis 0 0) ha00 A hA_pos hA_hi hs12_x6 hs12_x7
    obtain ⟨s22, g_r1, pc22, hs22_a1', hs22_x7, hs22_x6, hs22_x29, hs22_x31⟩ :=
      step_rem1_2d regions pc18 (centeredRem (basis 0 0) A) (basis 1 0) ha10 A hA_pos hA_hi
        hs18_x6 hs18_x7 (hs18_x29'.trans hs12_x29) hs18_x30 hs18_x31

    have hs22_a1 : s22.getReg .x11 = 0x200028#64 := hs22_a1'.trans (hs18_a1'.trans hs12_a1)
    have g_mid : GuardedRuns regions image s12 s22 10 16 := g_r0.thenDo g_r1

    set r0 := centeredRem (basis 0 0) A
    set r1 := centeredRem (basis 1 0) A
    obtain ⟨hshort_cent, _⟩ := dim2_centered_short basis ⟨hdet, hentries⟩ hA_hi

    let s23 := execInstrBr s22 (.BNE .x31 .x0 8)
    have g22 : GuardedRuns regions image s22 s23 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s22 22 (.base (.BNE .x31 .x0 8)) (by decide) pc22 rfl) rfl rfl
    have hs23_reg (r : Reg) : s23.getReg r = s22.getReg r := by
      dsimp [s23, execInstrBr]; split <;> simp

    by_cases hzero : r0 = 0 ∧ r1 = 0
    · have h31_zero : (s22.getReg .x31 != s22.getReg .x0) = false := by
        rw [hs22_x31, hzero.1, hzero.2, show s22.getReg .x0 = 0#64 from rfl]
        decide
      have pc23 : s23.pc = 0x105c#64 := by
        simp [s23, execInstrBr, h31_zero, pc22, MachineState.setPC]
      let s24 := execInstrBr s23 (.ADDI .x6 .x7 0)
      have g23 : GuardedRuns regions image s23 s24 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image s23 23 (.base (.ADDI .x6 .x7 0)) (by decide) pc23 rfl) rfl rfl
      have pc24 : s24.pc = 0x1060#64 := by change s23.pc + 4 = _; rw [pc23]; rfl
      have hs24_x6 : s24.getReg .x6 = BitVec.ofInt 64 (A : Int) := by
        change s23.getReg .x7 + signExtend12 0 = _
        rw [hs23_reg, hs22_x7, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofInt_natCast]
      have hs24_x29 : s24.getReg .x29 = BitVec.ofInt 64 0 := by
        change s23.getReg .x29 = _
        rw [hs23_reg, hs22_x29, hzero.2]
      have g_pre := g08.thenDo g_abs |>.thenDo g10 |>.thenDo g11 |>.thenDo g_mid |>.thenDo g22 |>.thenDo g23
      obtain ⟨hok, hout, hcyc⟩ := run_epilogue_2d (W := W) regions hpermS0 hpermS1 g_pre pc24
        (by change s23.getReg .x11 = _; rw [hs23_reg]; exact hs22_a1)
        (A : Int) 0 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hA_hi) (by decide) hs24_x6 hs24_x29 (by omega) (by omega)
      have hout_eq : (if r0 = 0 ∧ r1 = 0 then ![(A : Int), 0] else ![r0, r1]) = ![(A : Int), 0] :=
        ite_eq_left_iff.mpr (fun h => (h hzero).elim)
      rw [hout_eq] at hshort_cent
      exact ⟨hok, hout ▸ hshort_cent, hcyc⟩
    · have hr0_b := (centeredRem_mod_and_bound (basis 0 0) A hA_pos hA_hi ha00).2.2
      have hr1_b := (centeredRem_mod_and_bound (basis 1 0) A hA_pos hA_hi ha10).2.2
      have hr0_1 : -131071 ≤ r0 ∧ r0 ≤ 131071 := abs_le.mp hr0_b
      have hr1_1 : -131071 ≤ r1 ∧ r1 ≤ 131071 := abs_le.mp hr1_b
      have hr0_wide : |r0| ≤ 262143 := by rw [abs_le]; omega
      have hr1_wide : |r1| ≤ 262143 := by rw [abs_le]; omega
      have h31_nz : (s22.getReg .x31 != s22.getReg .x0) = true := by
        rw [hs22_x31, show s22.getReg .x0 = 0#64 from rfl, bne_iff_ne]
        intro hor
        apply hzero
        have hw0 : BitVec.ofInt 64 r0 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro idx _
          have hbit := congrArg (fun w => w.getLsbD idx) hor
          simp at hbit; simp [hbit.1]
        have hw1 : BitVec.ofInt 64 r1 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro idx _
          have hbit := congrArg (fun w => w.getLsbD idx) hor
          simp at hbit; simp [hbit.2]
        constructor
        · have hti := congrArg BitVec.toInt hw0
          rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega),
              show (0#64).toInt = 0 from rfl] at hti
          exact hti
        · have hti := congrArg BitVec.toInt hw1
          rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega),
              show (0#64).toInt = 0 from rfl] at hti
          exact hti
      have pc23 : s23.pc = 0x1060#64 := by
        simp [s23, execInstrBr, h31_nz, pc22, MachineState.setPC, signExtend13]
      have g_pre := g08.thenDo g_abs |>.thenDo g10 |>.thenDo g11 |>.thenDo g_mid |>.thenDo g22
      obtain ⟨hok, hout, hcyc⟩ := run_epilogue_2d (W := W) regions hpermS0 hpermS1 g_pre pc23
        (by rw [hs23_reg]; exact hs22_a1)
        r0 r1 hr0_wide hr1_wide
        (by rw [hs23_reg]; exact hs22_x6)
        (by rw [hs23_reg]; exact hs22_x29)
        (by omega) (by omega)
      have hout_eq : (if r0 = 0 ∧ r1 = 0 then ![(A : Int), 0] else ![r0, r1]) = ![r0, r1] :=
        ite_eq_right_iff.mpr (fun h => (hzero h).elim)
      rw [hout_eq] at hshort_cent
      exact ⟨hok, hout ▸ hshort_cent, hcyc⟩

end HermiteSVP.CenteredMod2D
