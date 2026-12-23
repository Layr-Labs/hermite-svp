import Submission.Input
import Submission.FirstColumn

namespace HermiteSVP.CenteredMod3D

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter RiscvChallenge

/-- 58-instruction loop-free RV64IM centered-modulo Cramer selector for `dim-3`. -/
def image : Image := ⟨[
  8729347, 181800035, 201855587, 33898115, 59063811, 17119363, 25508099, 42285443,
  50674179, 67451523, 75840259, 57248691, 56233011, 1099664307, 57869235, 57183155,
  56167475, 1099664307, 58624947, 1098089395, 55086003, 54070323, 1099664307, 58592179,
  24347571, 250979, 1081082803, 19128083, 68096611, 1302291, 18063251, 32477107,
  32703283, 41120563, 1105396531, 33459891, 41877171, 1106153139, 33426995, 41844275,
  1106120243, 30633907, 30404531, 1021027, 230163, 29734947, 30782499, 6664227,
  1049235, 1299, 115, 33895299, 17121027, 25509507, 41092019, 64950067,
  1105429427, 4160749795
], []⟩

abbrev spaceBits : Nat := 4800

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem ofInt_sub (x y : Int) :
    BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- `k = 1` execution proof (`p ∈ {1, 2, 3}`): 6 instructions / 6 cycles. -/
theorem run_dim1 {p W : Nat} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (enough : 6 ≤ W)
    (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p 1 image spaceBits gn gd
    let result := execute image W (riscvDimensionInitial p image basis spaceBits gn gd) (some regions)
    result.exit = .success ∧
      riscvDimensionOutput p 1 gn gd result.state = (fun _ => basis 0 0) ∧
      result.cycles ≤ W := by
  intro regions result
  set s0 := riscvDimensionInitial p image basis spaceBits gn gd
  have ha0 : s0.getReg .x10 = 0x200000#64 := rfl
  have ha1 : s0.getReg .x11 = 0x200010#64 := by dsimp [s0]; interval_cases p <;> rfl
  have ha2 : s0.getReg .x12 = 1#64 := rfl
  have ha3 : s0.getReg .x13 = 1#64 := by dsimp [s0]; interval_cases p <;> rfl
  have houtBase : riscvDimensionOutputBase p 1 = 0x200010 := by interval_cases p <;> decide
  have how : outputLimbs p gn gd = 1 := by interval_cases p <;> decide
  have hpermL : regions.permits image 0x200008 8 false = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermS : regions.permits image 0x200010 8 true = true := by dsimp [regions]; interval_cases p <;> decide
  have hmem0 : s0.getMem 0x200008#64 = BitVec.ofInt 64 (basis 0 0) :=
    Starter.initial_entry image basis hp1 (by omega) spaceBits gn gd 0 0

  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.BEQ .x12 .x13 184)
  let s3 := execInstrBr s2 (.SD .x11 .x6 0)
  let s4 := execInstrBr s3 (.ADDI .x5 .x0 1)
  let s5 := execInstrBr s4 (.ADDI .x10 .x0 0)

  have pc0 : s0.pc = 0x1000#64 := rfl
  have pc1 : s1.pc = 0x1004#64 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have pc2 : s2.pc = 0x10bc#64 := by
    have h12 : s1.getReg .x12 = 1#64 := ha2
    have h13 : s1.getReg .x13 = 1#64 := ha3
    simp [s2, execInstrBr, h12, h13, pc1, MachineState.setPC, signExtend13]
  have pc3 : s3.pc = 0x10c0#64 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x10c4#64 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have pc5 : s5.pc = 0x10c8#64 := by change s4.pc + 4 = _; rw [pc4]; rfl

  have hvalL : accessValid (0x200000#64 + 8#64) 8 = true := by decide
  have hvalS : accessValid (0x200010#64 + 0#64) 8 = true := by decide

  have st0 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hpermL
    · change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = some s1; rw [ha0, hvalL]; rfl
  have st1 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.BEQ .x12 .x13 184)) (by decide) pc1 rfl) rfl rfl
  have hs2_a1 : s2.getReg .x11 = 0x200010#64 := by
    have : s2.getReg .x11 = s1.getReg .x11 := by dsimp [s2, execInstrBr]; split <;> simp
    rw [this]; exact ha1
  have hs2_x6 : s2.getReg .x6 = BitVec.ofInt 64 (basis 0 0) := by
    have : s2.getReg .x6 = s1.getReg .x6 := by dsimp [s2, execInstrBr]; split <;> simp
    rw [this]; change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0]; exact hmem0
  have st2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 47 (.base (.SD .x11 .x6 0)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true; rw [hs2_a1]; exact hpermS
    · change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = some s3; rw [hs2_a1, hvalS]; rfl
  have st3 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 48 (.base (.ADDI .x5 .x0 1)) (by decide) pc3 rfl) rfl rfl
  have st4 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 49 (.base (.ADDI .x10 .x0 0)) (by decide) pc4 rfl) rfl rfl

  have chain := st0.thenDo st1 |>.thenDo st2 |>.thenDo st3 |>.thenDo st4
  have halted := chain.halt_success
    (fetch_of_code image s5 50 (.base .ECALL) (by decide) pc5 rfl) rfl rfl (W - 6)
  have hW : W = (1 + 1 + 1 + 1 + 1) + ((W - 6) + 1) := by omega
  have hmem5 : s5.getMem 0x200010#64 = BitVec.ofInt 64 (basis 0 0) := by
    change (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x6)).getMem 0x200010#64 = _
    rw [hs2_a1, hs2_x6, BitVec.add_zero, readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  have hb := input.2 0 0
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  rw [hbits] at hb
  have hdec : (s5.getMem 0x200010#64).toInt = basis 0 0 := by
    rw [hmem5]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  dsimp only [result]
  rw [hW, halted]
  refine ⟨rfl, ?_, by dsimp; omega⟩
  funext i; fin_cases i
  simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
  exact hdec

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
    simp [wh, wA, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hsh : wA <<< 17 = BitVec.ofNat 64 (131072 * A) := by
    apply BitVec.eq_of_toNat_eq
    simp only [wA, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : A < 2^64), Nat.shiftLeft_eq]
    have hmul : A * 2^17 = 131072 * A := by ring
    rw [hmul, Nat.mod_eq_of_lt (by omega : 131072 * A < 2^64)]
  have hwbias : wbias = BitVec.ofNat 64 (biasNat A) := by
    dsimp [wbias, biasNat]; rw [hsh, hwh, ← BitVec.ofNat_add]
  set num : Int := z + (biasNat A : Int)
  have hnum_nn : 0 ≤ num := by dsimp [num, biasNat]; omega
  have hsum : BitVec.ofInt 64 z + wbias = BitVec.ofNat 64 num.toNat := by
    rw [hwbias, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
        ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hnum_nn]
  have hwA_beq : (wA == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    have := congrArg BitVec.toNat heq
    simp only [wA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : A < 2^64),
      show (0#64).toNat = 0 from rfl] at this
    omega
  have hremu : rv64_remu (BitVec.ofNat 64 num.toNat) wA = BitVec.ofNat 64 (num.toNat % A) := by
    unfold rv64_remu; rw [hwA_beq]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hnum_lt : num.toNat < 2^64 := by dsimp [num, biasNat]; omega
    simp only [wA, BitVec.toNat_umod, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hnum_lt, Nat.mod_eq_of_lt (by omega : A < 2^64),
        Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by omega)) (by omega))]
  rw [hsum, hremu, hwh, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ofInt_sub]
  rfl

/-- Shared 3-store epilogue at `0x10b4` (instructions 45..50, 6 steps / 6 cycles). -/
private theorem run_epilogue_3w {W steps cyc : Nat} {s0 s : State}
    (regions : MemoryRegions) (outBase : Nat)
    (hbase_lt : outBase + 24 ≤ 0x300000) (hbase_al : outBase % 8 = 0)
    (hperm0 : regions.permits image outBase 8 true = true)
    (hperm1 : regions.permits image (outBase + 8) 8 true = true)
    (hperm2 : regions.permits image (outBase + 16) 8 true = true)
    (hpre : GuardedRuns regions image s0 s steps cyc)
    (hpc : s.pc = 0x10b4#64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (v0 v1 v2 : Int)
    (hx6 : s.getReg .x6 = BitVec.ofInt 64 v0)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 v1)
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 v2)
    (hsteps_le : steps ≤ cyc) (henough : cyc + 6 ≤ W) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧
      res.state.getMem (BitVec.ofNat 64 outBase) = BitVec.ofInt 64 v0 ∧
      res.state.getMem (BitVec.ofNat 64 (outBase + 8)) = BitVec.ofInt 64 v1 ∧
      res.state.getMem (BitVec.ofNat 64 (outBase + 16)) = BitVec.ofInt 64 v2 ∧
      res.cycles ≤ W := by
  intro res
  let e1 := execInstrBr s (.SD .x11 .x28 16)
  let e2 := execInstrBr e1 (.SD .x11 .x29 8)
  let e3 := execInstrBr e2 (.SD .x11 .x6 0)
  let e4 := execInstrBr e3 (.ADDI .x5 .x0 1)
  let e5 := execInstrBr e4 (.ADDI .x10 .x0 0)
  have pce1 : e1.pc = 0x10b8#64 := by change s.pc + 4 = _; rw [hpc]; rfl
  have pce2 : e2.pc = 0x10bc#64 := by change e1.pc + 4 = _; rw [pce1]; rfl
  have pce3 : e3.pc = 0x10c0#64 := by change e2.pc + 4 = _; rw [pce2]; rfl
  have pce4 : e4.pc = 0x10c4#64 := by change e3.pc + 4 = _; rw [pce3]; rfl
  have pce5 : e5.pc = 0x10c8#64 := by change e4.pc + 4 = _; rw [pce4]; rfl

  have haddr0 : BitVec.ofNat 64 outBase + signExtend12 0 = BitVec.ofNat 64 outBase := by
    rw [show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
  have haddr8 : BitVec.ofNat 64 outBase + signExtend12 8 = BitVec.ofNat 64 (outBase + 8) := by
    change BitVec.ofNat 64 outBase + BitVec.ofNat 64 8 = _; rw [← BitVec.ofNat_add]
  have haddr16 : BitVec.ofNat 64 outBase + signExtend12 16 = BitVec.ofNat 64 (outBase + 16) := by
    change BitVec.ofNat 64 outBase + BitVec.ofNat 64 16 = _; rw [← BitVec.ofNat_add]

  have mk_av (off : Nat) (hoff : off ≤ 16) (hal : off % 8 = 0) :
      accessValid (BitVec.ofNat 64 (outBase + off)) 8 = true := by
    have hlt : outBase + off < 2^64 := by omega
    have hnat : (BitVec.ofNat 64 (outBase + off)).toNat = outBase + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hmem : outBase + off + 8 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
    have hmod : (outBase + off) % 8 = 0 := by omega
    simp [accessValid, rangeValid, hnat, hmem, hmod]

  have hav0 : accessValid (BitVec.ofNat 64 outBase) 8 = true := by
    simpa only [Nat.add_zero] using mk_av 0 (by omega) (by omega)
  have hav8 := mk_av 8 (by omega) (by omega)
  have hav16 := mk_av 16 (by omega) (by omega)

  have st45 : GuardedRuns regions image s e1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 45 (.base (.SD .x11 .x28 16)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + signExtend12 16).toNat 8 true = true
      rw [ha1, haddr16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hperm2
    · change (if accessValid (s.getReg .x11 + signExtend12 16) 8 then some e1 else none) = some e1
      rw [ha1, haddr16, hav16]; rfl
  have st46 : GuardedRuns regions image e1 e2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image e1 46 (.base (.SD .x11 .x29 8)) (by decide) pce1 rfl)
    · change regions.permits image (s.getReg .x11 + signExtend12 8).toNat 8 true = true
      rw [ha1, haddr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hperm1
    · change (if accessValid (s.getReg .x11 + signExtend12 8) 8 then some e2 else none) = some e2
      rw [ha1, haddr8, hav8]; rfl
  have st47 : GuardedRuns regions image e2 e3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image e2 47 (.base (.SD .x11 .x6 0)) (by decide) pce2 rfl)
    · change regions.permits image (s.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [ha1, haddr0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hperm0
    · change (if accessValid (s.getReg .x11 + signExtend12 0) 8 then some e3 else none) = some e3
      rw [ha1, haddr0, hav0]; rfl
  have st48 : GuardedRuns regions image e3 e4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e3 48 (.base (.ADDI .x5 .x0 1)) (by decide) pce3 rfl) rfl rfl
  have st49 : GuardedRuns regions image e4 e5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e4 49 (.base (.ADDI .x10 .x0 0)) (by decide) pce4 rfl) rfl rfl

  have chain := hpre.thenDo st45 |>.thenDo st46 |>.thenDo st47 |>.thenDo st48 |>.thenDo st49
  have halted := chain.halt_success
    (fetch_of_code image e5 50 (.base .ECALL) (by decide) pce5 rfl) rfl rfl (W - (steps + 6))
  have hW : W = (steps + 1 + 1 + 1 + 1 + 1) + ((W - (steps + 6)) + 1) := by omega

  have hne_8_0 : BitVec.ofNat 64 (outBase + 8) ≠ BitVec.ofNat 64 outBase := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outBase + 8 < 2^64),
      Nat.mod_eq_of_lt (by omega : outBase < 2^64)] at this; omega
  have hne_16_0 : BitVec.ofNat 64 (outBase + 16) ≠ BitVec.ofNat 64 outBase := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outBase + 16 < 2^64),
      Nat.mod_eq_of_lt (by omega : outBase < 2^64)] at this; omega
  have hne_16_8 : BitVec.ofNat 64 (outBase + 16) ≠ BitVec.ofNat 64 (outBase + 8) := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outBase + 16 < 2^64),
      Nat.mod_eq_of_lt (by omega : outBase + 8 < 2^64)] at this; omega

  have hm0 : e5.getMem (BitVec.ofNat 64 outBase) = BitVec.ofInt 64 v0 := by
    change (((s.setMem (s.getReg .x11 + signExtend12 16) (s.getReg .x28)).setMem
      (s.getReg .x11 + signExtend12 8) (s.getReg .x29)).setMem
      (s.getReg .x11 + signExtend12 0) (s.getReg .x6)).getMem (BitVec.ofNat 64 outBase) = _
    rw [ha1, haddr0, hx6, readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  have hm1 : e5.getMem (BitVec.ofNat 64 (outBase + 8)) = BitVec.ofInt 64 v1 := by
    change (((s.setMem (s.getReg .x11 + signExtend12 16) (s.getReg .x28)).setMem
      (s.getReg .x11 + signExtend12 8) (s.getReg .x29)).setMem
      (s.getReg .x11 + signExtend12 0) (s.getReg .x6)).getMem (BitVec.ofNat 64 (outBase + 8)) = _
    rw [ha1, haddr0, haddr8, hx29, readMem_writeMem, ite_eq_right_iff.mpr (fun h => (hne_8_0 h).elim),
        readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  have hm2 : e5.getMem (BitVec.ofNat 64 (outBase + 16)) = BitVec.ofInt 64 v2 := by
    change (((s.setMem (s.getReg .x11 + signExtend12 16) (s.getReg .x28)).setMem
      (s.getReg .x11 + signExtend12 8) (s.getReg .x29)).setMem
      (s.getReg .x11 + signExtend12 0) (s.getReg .x6)).getMem (BitVec.ofNat 64 (outBase + 16)) = _
    rw [ha1, haddr0, haddr8, haddr16, hx28, readMem_writeMem, ite_eq_right_iff.mpr (fun h => (hne_16_0 h).elim),
        readMem_writeMem, ite_eq_right_iff.mpr (fun h => (hne_16_8 h).elim),
        readMem_writeMem, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]

  dsimp only [res]
  rw [hW, halted]
  exact ⟨rfl, hm0, hm1, hm2, by dsimp; omega⟩

/-- Shared centered-modulo block a (instructions 29..34): computes `h`, `bias`, and `r0`. -/
private theorem step_rem0_3d {s29 : State} (regions : MemoryRegions)
    (hpc : s29.pc = 0x1074#64)
    (c0 : Int) (hc0 : |c0| ≤ 131071)
    (A : Nat) (hA1 : 1 ≤ A) (hA2 : A ≤ 262143)
    (hx6 : s29.getReg .x6 = BitVec.ofInt 64 c0)
    (hx7 : s29.getReg .x7 = BitVec.ofNat 64 A) :
    ∃ s35, GuardedRuns regions image s29 s35 6 9 ∧
      s35.pc = 0x108c#64 ∧
      s35.getReg .x11 = s29.getReg .x11 ∧
      s35.getReg .x7 = BitVec.ofNat 64 A ∧
      s35.getReg .x29 = s29.getReg .x29 ∧
      s35.getReg .x28 = s29.getReg .x28 ∧
      s35.getReg .x30 = (BitVec.ofNat 64 A) >>> 1 ∧
      s35.getReg .x31 = ((BitVec.ofNat 64 A) <<< 17) + ((BitVec.ofNat 64 A) >>> 1) ∧
      s35.getReg .x6 = BitVec.ofInt 64 (centeredRem c0 A) := by
  let s30 := execInstrBr s29 (.SRLI .x30 .x7 1)
  let s31 := execInstrBr s30 (.SLLI .x31 .x7 17)
  let s32 := execInstrBr s31 (.ADD .x31 .x31 .x30)
  let s33 := execInstrBr s32 (.ADD .x6 .x6 .x31)
  let s34 := execInstrBr s33 (.REMU .x6 .x6 .x7)
  let s35 := execInstrBr s34 (.SUB .x6 .x6 .x30)
  have pc30 : s30.pc = 0x1078#64 := by change s29.pc + 4 = _; rw [hpc]; rfl
  have pc31 : s31.pc = 0x107c#64 := by change s30.pc + 4 = _; rw [pc30]; rfl
  have pc32 : s32.pc = 0x1080#64 := by change s31.pc + 4 = _; rw [pc31]; rfl
  have pc33 : s33.pc = 0x1084#64 := by change s32.pc + 4 = _; rw [pc32]; rfl
  have pc34 : s34.pc = 0x1088#64 := by change s33.pc + 4 = _; rw [pc33]; rfl
  have pc35 : s35.pc = 0x108c#64 := by change s34.pc + 4 = _; rw [pc34]; rfl
  have g29 : GuardedRuns regions image s29 s30 1 1 := GuardedRuns.ordinary (fetch_of_code image s29 29 (.base (.SRLI .x30 .x7 1)) (by decide) hpc rfl) rfl rfl
  have g30 : GuardedRuns regions image s30 s31 1 1 := GuardedRuns.ordinary (fetch_of_code image s30 30 (.base (.SLLI .x31 .x7 17)) (by decide) pc30 rfl) rfl rfl
  have g31 : GuardedRuns regions image s31 s32 1 1 := GuardedRuns.ordinary (fetch_of_code image s31 31 (.base (.ADD .x31 .x31 .x30)) (by decide) pc31 rfl) rfl rfl
  have g32 : GuardedRuns regions image s32 s33 1 1 := GuardedRuns.ordinary (fetch_of_code image s32 32 (.base (.ADD .x6 .x6 .x31)) (by decide) pc32 rfl) rfl rfl
  have g33 : GuardedRuns regions image s33 s34 1 4 := GuardedRuns.ordinary (fetch_of_code image s33 33 (.base (.REMU .x6 .x6 .x7)) (by decide) pc33 rfl) rfl rfl
  have g34 : GuardedRuns regions image s34 s35 1 1 := GuardedRuns.ordinary (fetch_of_code image s34 34 (.base (.SUB .x6 .x6 .x30)) (by decide) pc34 rfl) rfl rfl
  refine ⟨s35, g29.thenDo g30 |>.thenDo g31 |>.thenDo g32 |>.thenDo g33 |>.thenDo g34,
    pc35, rfl, hx7, rfl, rfl, ?_, ?_, ?_⟩
  · change s29.getReg .x7 >>> 1 = _; rw [hx7]
  · change (s29.getReg .x7 <<< 17) + (s29.getReg .x7 >>> 1) = _; rw [hx7]
  · change rv64_remu (s29.getReg .x6 + ((s29.getReg .x7 <<< 17) + (s29.getReg .x7 >>> 1)))
        (s29.getReg .x7) - (s29.getReg .x7 >>> 1) = _
    rw [hx6, hx7]; exact rv64_centeredRem_eq c0 A hA1 hA2 hc0

/-- Shared centered-modulo block b1 (instructions 35..37): computes `r1`. -/
private theorem step_rem1_3d {s35 : State} (regions : MemoryRegions)
    (hpc : s35.pc = 0x108c#64)
    (r0 c1 : Int) (hc1 : |c1| ≤ 131071)
    (A : Nat) (hA1 : 1 ≤ A) (hA2 : A ≤ 262143)
    (hx6 : s35.getReg .x6 = BitVec.ofInt 64 r0)
    (hx7 : s35.getReg .x7 = BitVec.ofNat 64 A)
    (hx29 : s35.getReg .x29 = BitVec.ofInt 64 c1)
    (hx30 : s35.getReg .x30 = (BitVec.ofNat 64 A) >>> 1)
    (hx31 : s35.getReg .x31 = ((BitVec.ofNat 64 A) <<< 17) + ((BitVec.ofNat 64 A) >>> 1)) :
    ∃ s38, GuardedRuns regions image s35 s38 3 6 ∧
      s38.pc = 0x1098#64 ∧
      s38.getReg .x11 = s35.getReg .x11 ∧
      s38.getReg .x7 = BitVec.ofNat 64 A ∧
      s38.getReg .x6 = BitVec.ofInt 64 r0 ∧
      s38.getReg .x28 = s35.getReg .x28 ∧
      s38.getReg .x30 = (BitVec.ofNat 64 A) >>> 1 ∧
      s38.getReg .x31 = ((BitVec.ofNat 64 A) <<< 17) + ((BitVec.ofNat 64 A) >>> 1) ∧
      s38.getReg .x29 = BitVec.ofInt 64 (centeredRem c1 A) := by
  let s36 := execInstrBr s35 (.ADD .x29 .x29 .x31)
  let s37 := execInstrBr s36 (.REMU .x29 .x29 .x7)
  let s38 := execInstrBr s37 (.SUB .x29 .x29 .x30)
  have pc36 : s36.pc = 0x1090#64 := by change s35.pc + 4 = _; rw [hpc]; rfl
  have pc37 : s37.pc = 0x1094#64 := by change s36.pc + 4 = _; rw [pc36]; rfl
  have pc38 : s38.pc = 0x1098#64 := by change s37.pc + 4 = _; rw [pc37]; rfl
  have g35 : GuardedRuns regions image s35 s36 1 1 := GuardedRuns.ordinary (fetch_of_code image s35 35 (.base (.ADD .x29 .x29 .x31)) (by decide) hpc rfl) rfl rfl
  have g36 : GuardedRuns regions image s36 s37 1 4 := GuardedRuns.ordinary (fetch_of_code image s36 36 (.base (.REMU .x29 .x29 .x7)) (by decide) pc36 rfl) rfl rfl
  have g37 : GuardedRuns regions image s37 s38 1 1 := GuardedRuns.ordinary (fetch_of_code image s37 37 (.base (.SUB .x29 .x29 .x30)) (by decide) pc37 rfl) rfl rfl
  refine ⟨s38, g35.thenDo g36 |>.thenDo g37, pc38, rfl, hx7, hx6, rfl, hx30, hx31, ?_⟩
  change rv64_remu (s35.getReg .x29 + s35.getReg .x31) (s35.getReg .x7) - s35.getReg .x30 = _
  rw [hx29, hx31, hx7, hx30]; exact rv64_centeredRem_eq c1 A hA1 hA2 hc1

/-- Shared centered-modulo block b2 (instructions 38..42): computes `r2` and `r0 ||| r1 ||| r2`. -/
private theorem step_rem2_3d {s38 : State} (regions : MemoryRegions)
    (hpc : s38.pc = 0x1098#64)
    (r0 r1 c2 : Int) (hc2 : |c2| ≤ 131071)
    (A : Nat) (hA1 : 1 ≤ A) (hA2 : A ≤ 262143)
    (hx6 : s38.getReg .x6 = BitVec.ofInt 64 r0)
    (hx7 : s38.getReg .x7 = BitVec.ofNat 64 A)
    (hx29 : s38.getReg .x29 = BitVec.ofInt 64 r1)
    (hx28 : s38.getReg .x28 = BitVec.ofInt 64 c2)
    (hx30 : s38.getReg .x30 = (BitVec.ofNat 64 A) >>> 1)
    (hx31 : s38.getReg .x31 = ((BitVec.ofNat 64 A) <<< 17) + ((BitVec.ofNat 64 A) >>> 1)) :
    ∃ s43, GuardedRuns regions image s38 s43 5 8 ∧
      s43.pc = 0x10ac#64 ∧
      s43.getReg .x11 = s38.getReg .x11 ∧
      s43.getReg .x7 = BitVec.ofNat 64 A ∧
      s43.getReg .x6 = BitVec.ofInt 64 r0 ∧
      s43.getReg .x29 = BitVec.ofInt 64 r1 ∧
      s43.getReg .x28 = BitVec.ofInt 64 (centeredRem c2 A) ∧
      s43.getReg .x31 = (BitVec.ofInt 64 r0 ||| BitVec.ofInt 64 r1) |||
                        BitVec.ofInt 64 (centeredRem c2 A) := by
  let s39 := execInstrBr s38 (.ADD .x28 .x28 .x31)
  let s40 := execInstrBr s39 (.REMU .x28 .x28 .x7)
  let s41 := execInstrBr s40 (.SUB .x28 .x28 .x30)
  let s42 := execInstrBr s41 (.OR .x31 .x6 .x29)
  let s43 := execInstrBr s42 (.OR .x31 .x31 .x28)
  have pc39 : s39.pc = 0x109c#64 := by change s38.pc + 4 = _; rw [hpc]; rfl
  have pc40 : s40.pc = 0x10a0#64 := by change s39.pc + 4 = _; rw [pc39]; rfl
  have pc41 : s41.pc = 0x10a4#64 := by change s40.pc + 4 = _; rw [pc40]; rfl
  have pc42 : s42.pc = 0x10a8#64 := by change s41.pc + 4 = _; rw [pc41]; rfl
  have pc43 : s43.pc = 0x10ac#64 := by change s42.pc + 4 = _; rw [pc42]; rfl
  have g38 : GuardedRuns regions image s38 s39 1 1 := GuardedRuns.ordinary (fetch_of_code image s38 38 (.base (.ADD .x28 .x28 .x31)) (by decide) hpc rfl) rfl rfl
  have g39 : GuardedRuns regions image s39 s40 1 4 := GuardedRuns.ordinary (fetch_of_code image s39 39 (.base (.REMU .x28 .x28 .x7)) (by decide) pc39 rfl) rfl rfl
  have g40 : GuardedRuns regions image s40 s41 1 1 := GuardedRuns.ordinary (fetch_of_code image s40 40 (.base (.SUB .x28 .x28 .x30)) (by decide) pc40 rfl) rfl rfl
  have g41 : GuardedRuns regions image s41 s42 1 1 := GuardedRuns.ordinary (fetch_of_code image s41 41 (.base (.OR .x31 .x6 .x29)) (by decide) pc41 rfl) rfl rfl
  have g42 : GuardedRuns regions image s42 s43 1 1 := GuardedRuns.ordinary (fetch_of_code image s42 42 (.base (.OR .x31 .x31 .x28)) (by decide) pc42 rfl) rfl rfl
  have hr2 : rv64_remu (s38.getReg .x28 + s38.getReg .x31) (s38.getReg .x7) - s38.getReg .x30 =
      BitVec.ofInt 64 (centeredRem c2 A) := by
    rw [hx28, hx31, hx7, hx30]; exact rv64_centeredRem_eq c2 A hA1 hA2 hc2
  refine ⟨s43, g38.thenDo g39 |>.thenDo g40 |>.thenDo g41 |>.thenDo g42,
    pc43, rfl, hx7, hx6, hx29, hr2, ?_⟩
  change (s38.getReg .x6 ||| s38.getReg .x29) |||
    (rv64_remu (s38.getReg .x28 + s38.getReg .x31) (s38.getReg .x7) - s38.getReg .x30) = _
  rw [hx6, hx29, hr2]

/-- Shared tail from `det_abs` (`0x1064`, instructions 25..50) used by BOTH `k = 2` and `k = 3`. -/
private theorem run_shared_tail {W steps cyc : Nat} {s0 s25 : State}
    (regions : MemoryRegions) (outBase : Nat)
    (hbase_lt : outBase + 24 ≤ 0x300000) (hbase_al : outBase % 8 = 0)
    (hperm0 : regions.permits image outBase 8 true = true)
    (hperm1 : regions.permits image (outBase + 8) 8 true = true)
    (hperm2 : regions.permits image (outBase + 16) 8 true = true)
    (hpre : GuardedRuns regions image s0 s25 steps cyc)
    (hpc : s25.pc = 0x1064#64)
    (ha1 : s25.getReg .x11 = BitVec.ofNat 64 outBase)
    (c0 c1 c2 D : Int)
    (hc0 : |c0| ≤ 131071) (hc1 : |c1| ≤ 131071) (hc2 : |c2| ≤ 131071)
    (hD_nz : D ≠ 0) (hD_bd : (-36028797018963968 : Int) ≤ D ∧ D ≤ 36028797018963968)
    (hx6 : s25.getReg .x6 = BitVec.ofInt 64 c0)
    (hx29 : s25.getReg .x29 = BitVec.ofInt 64 c1)
    (hx28 : s25.getReg .x28 = BitVec.ofInt 64 c2)
    (hx7 : s25.getReg .x7 = BitVec.ofInt 64 D)
    (hsteps_le : steps ≤ cyc) (henough : cyc + 35 ≤ W) :
    let A := D.natAbs
    let r0 := centeredRem c0 A
    let r1 := centeredRem c1 A
    let r2 := centeredRem c2 A
    let v : Fin 3 → Int :=
      if 262144 ≤ A then ![c0, c1, c2]
      else if r0 = 0 ∧ r1 = 0 ∧ r2 = 0 then ![(A : Int), 0, 0]
      else ![r0, r1, r2]
    let res := execute image W s0 (some regions)
    res.exit = .success ∧
      res.state.getMem (BitVec.ofNat 64 outBase) = BitVec.ofInt 64 (v 0) ∧
      res.state.getMem (BitVec.ofNat 64 (outBase + 8)) = BitVec.ofInt 64 (v 1) ∧
      res.state.getMem (BitVec.ofNat 64 (outBase + 16)) = BitVec.ofInt 64 (v 2) ∧
      (∀ idx : Fin 3, |v idx| ≤ 262143) ∧
      res.cycles ≤ W := by
  intro A r0 r1 r2 v res
  have hA_pos : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hD_nz)
  have hA_lt : A < 2^56 := by
    have h1 : (A : Int) < 72057594037927936 := by
      dsimp [A]; rcases Int.natAbs_eq D with h | h <;> linarith [hD_bd.1, hD_bd.2]
    exact_mod_cast h1

  have habs : ∃ s27 st_a cyc_a,
      st_a ≤ cyc_a ∧ cyc_a ≤ 2 ∧
      GuardedRuns regions image s25 s27 st_a cyc_a ∧
      s27.pc = 0x106c#64 ∧
      s27.getReg .x11 = BitVec.ofNat 64 outBase ∧
      s27.getReg .x6 = BitVec.ofInt 64 c0 ∧
      s27.getReg .x29 = BitVec.ofInt 64 c1 ∧
      s27.getReg .x28 = BitVec.ofInt 64 c2 ∧
      s27.getReg .x7 = BitVec.ofNat 64 A := by
    let s26 := execInstrBr s25 (.BGE .x7 .x0 8)
    have g25 : GuardedRuns regions image s25 s26 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s25 25 (.base (.BGE .x7 .x0 8)) (by decide) hpc rfl) rfl rfl
    have reg26 (r : Reg) : s26.getReg r = s25.getReg r := by dsimp [s26, execInstrBr]; split <;> simp
    by_cases hD_nn : 0 ≤ D
    · have hslt : (s25.getReg .x7).slt (s25.getReg .x0) = false := by
        rw [hx7, show s25.getReg .x0 = 0#64 from rfl]; unfold BitVec.slt
        rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega),
            show (0#64).toInt = 0 from rfl]; simp [hD_nn]
      have pc26 : s26.pc = 0x106c#64 := by simp [s26, execInstrBr, hslt, hpc, MachineState.setPC, signExtend13]
      refine ⟨s26, 1, 1, le_rfl, by omega, g25, pc26, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg26]; exact ha1
      · rw [reg26]; exact hx6
      · rw [reg26]; exact hx29
      · rw [reg26]; exact hx28
      · rw [reg26, hx7, ← BitVec.ofInt_natCast]; congr 1; dsimp [A]; omega
    · have hslt : (s25.getReg .x7).slt (s25.getReg .x0) = true := by
        rw [hx7, show s25.getReg .x0 = 0#64 from rfl]; unfold BitVec.slt
        rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by omega) (by omega),
            show (0#64).toInt = 0 from rfl]; simp; omega
      have pc26 : s26.pc = 0x1068#64 := by simp [s26, execInstrBr, hslt, hpc, MachineState.setPC]
      let s27 := execInstrBr s26 (.SUB .x7 .x0 .x7)
      have g26 : GuardedRuns regions image s26 s27 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image s26 26 (.base (.SUB .x7 .x0 .x7)) (by decide) pc26 rfl) rfl rfl
      have pc27 : s27.pc = 0x106c#64 := by change s26.pc + 4 = _; rw [pc26]; rfl
      refine ⟨s27, 2, 2, le_rfl, le_rfl, g25.thenDo g26, pc27, ?_, ?_, ?_, ?_, ?_⟩
      · change s26.getReg .x11 = _; rw [reg26]; exact ha1
      · change s26.getReg .x6 = _; rw [reg26]; exact hx6
      · change s26.getReg .x29 = _; rw [reg26]; exact hx29
      · change s26.getReg .x28 = _; rw [reg26]; exact hx28
      · change s26.getReg .x0 - s26.getReg .x7 = _
        rw [show s26.getReg .x0 = BitVec.ofInt 64 0 from rfl, reg26, hx7, ofInt_sub, ← BitVec.ofInt_natCast]
        congr 1; dsimp [A]; omega

  obtain ⟨s27, st_a, cyc_a, hst_a, hcyc_a, g_abs, pc27, hs27_a1, hs27_x6, hs27_x29, hs27_x28, hs27_x7⟩ := habs

  let s28 := execInstrBr s27 (.SRLI .x30 .x7 18)
  let s29 := execInstrBr s28 (.BNE .x30 .x0 68)
  have pc28 : s28.pc = 0x1070#64 := by change s27.pc + 4 = _; rw [pc27]; rfl
  have g27 : GuardedRuns regions image s27 s28 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s27 27 (.base (.SRLI .x30 .x7 18)) (by decide) pc27 rfl) rfl rfl
  have g28 : GuardedRuns regions image s28 s29 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s28 28 (.base (.BNE .x30 .x0 68)) (by decide) pc28 rfl) rfl rfl
  have hs28_x30 : s28.getReg .x30 = BitVec.ofNat 64 (A / 262144) := by
    change (s27.getReg .x7) >>> 18 = _; rw [hs27_x7]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : A < 2^64)]; omega
  have hs29_reg (r : Reg) : s29.getReg r = s28.getReg r := by dsimp [s29, execInstrBr]; split <;> simp

  have hc0_b := abs_le.mp hc0
  have hc1_b := abs_le.mp hc1
  have hc2_b := abs_le.mp hc2

  by_cases hA_big : 262144 ≤ A
  · have hv_eq : v = ![c0, c1, c2] := ite_eq_left_iff.mpr (fun h => (h hA_big).elim)
    have hne : (s28.getReg .x30 != s28.getReg .x0) = true := by
      rw [hs28_x30, show s28.getReg .x0 = 0#64 from rfl, bne_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : A / 262144 < 2^64),
        show (0#64).toNat = 0 from rfl] at this; omega
    have pc29 : s29.pc = 0x10b4#64 := by simp [s29, execInstrBr, hne, pc28, MachineState.setPC, signExtend13]
    have g_all := hpre.thenDo g_abs |>.thenDo g27 |>.thenDo g28
    obtain ⟨hok, hm0, hm1, hm2, hcyc⟩ := run_epilogue_3w (W := W) regions outBase hbase_lt hbase_al
      hperm0 hperm1 hperm2 g_all pc29 (by rw [hs29_reg]; exact hs27_a1)
      c0 c1 c2 (by rw [hs29_reg]; exact hs27_x6) (by rw [hs29_reg]; exact hs27_x29) (by rw [hs29_reg]; exact hs27_x28)
      (by omega) (by omega)
    rw [hv_eq]
    refine ⟨hok, hm0, hm1, hm2, ?_, hcyc⟩
    intro idx; fin_cases idx <;> (simp; omega)
  · have hA_hi : A ≤ 262143 := by omega
    have hne : (s28.getReg .x30 != s28.getReg .x0) = false := by
      rw [hs28_x30, show s28.getReg .x0 = 0#64 from rfl, show A / 262144 = 0 by omega]; decide
    have pc29 : s29.pc = 0x1074#64 := by simp [s29, execInstrBr, hne, pc28, MachineState.setPC]

    have hs29_a1 : s29.getReg .x11 = BitVec.ofNat 64 outBase := by rw [hs29_reg]; exact hs27_a1
    have hs29_x6 : s29.getReg .x6 = BitVec.ofInt 64 c0 := by rw [hs29_reg]; exact hs27_x6
    have hs29_x29 : s29.getReg .x29 = BitVec.ofInt 64 c1 := by rw [hs29_reg]; exact hs27_x29
    have hs29_x28 : s29.getReg .x28 = BitVec.ofInt 64 c2 := by rw [hs29_reg]; exact hs27_x28
    have hs29_x7 : s29.getReg .x7 = BitVec.ofNat 64 A := by rw [hs29_reg]; exact hs27_x7

    obtain ⟨s35, gr0, pc35, hs35_a1', hs35_x7, hs35_x29', hs35_x28', hs35_x30, hs35_x31, hs35_x6⟩ :=
      step_rem0_3d regions pc29 c0 hc0 A hA_pos hA_hi hs29_x6 hs29_x7
    obtain ⟨s38, gr1, pc38, hs38_a1', hs38_x7, hs38_x6, hs38_x28', hs38_x30, hs38_x31, hs38_x29⟩ :=
      step_rem1_3d regions pc35 r0 c1 hc1 A hA_pos hA_hi hs35_x6 hs35_x7 (hs35_x29'.trans hs29_x29) hs35_x30 hs35_x31
    obtain ⟨s43, gr2, pc43, hs43_a1', hs43_x7_eq, hs43_x6, hs43_x29, hs43_x28, hs43_x31⟩ :=
      step_rem2_3d regions pc38 r0 r1 c2 hc2 A hA_pos hA_hi hs38_x6 hs38_x7 hs38_x29 (hs38_x28'.trans (hs35_x28'.trans hs29_x28)) hs38_x30 hs38_x31

    have hs43_a1 : s43.getReg .x11 = BitVec.ofNat 64 outBase :=
      hs43_a1'.trans (hs38_a1'.trans (hs35_a1'.trans hs29_a1))
    have g_mid : GuardedRuns regions image s29 s43 14 23 := gr0.thenDo gr1 |>.thenDo gr2

    let s44 := execInstrBr s43 (.BNE .x31 .x0 8)
    have g43 : GuardedRuns regions image s43 s44 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s43 43 (.base (.BNE .x31 .x0 8)) (by decide) pc43 rfl) rfl rfl
    have hs44_reg (r : Reg) : s44.getReg r = s43.getReg r := by dsimp [s44, execInstrBr]; split <;> simp

    by_cases hzero : r0 = 0 ∧ r1 = 0 ∧ r2 = 0
    · have hv_eq : v = ![(A : Int), 0, 0] := by
        dsimp [v]
        rw [ite_eq_right_iff.mpr (fun h => (hA_big h).elim),
            ite_eq_left_iff.mpr (fun h => (h hzero).elim)]
      have h31_z : (s43.getReg .x31 != s43.getReg .x0) = false := by
        rw [hs43_x31, show centeredRem c2 A = r2 from rfl,
            hzero.1, hzero.2.1, hzero.2.2, show s43.getReg .x0 = 0#64 from rfl]; decide
      have pc44 : s44.pc = 0x10b0#64 := by simp [s44, execInstrBr, h31_z, pc43, MachineState.setPC]
      let s45 := execInstrBr s44 (.ADDI .x6 .x7 0)
      have g44 : GuardedRuns regions image s44 s45 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image s44 44 (.base (.ADDI .x6 .x7 0)) (by decide) pc44 rfl) rfl rfl
      have pc45 : s45.pc = 0x10b4#64 := by change s44.pc + 4 = _; rw [pc44]; rfl
      have hs45_x6 : s45.getReg .x6 = BitVec.ofInt 64 (A : Int) := by
        change s44.getReg .x7 + signExtend12 0 = _
        rw [hs44_reg, hs43_x7_eq, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofInt_natCast]
      have hs45_x29 : s45.getReg .x29 = BitVec.ofInt 64 0 := by
        change s44.getReg .x29 = _; rw [hs44_reg, hs43_x29, hzero.2.1]
      have hs45_x28 : s45.getReg .x28 = BitVec.ofInt 64 0 := by
        change s44.getReg .x28 = _; rw [hs44_reg, hs43_x28, show centeredRem c2 A = r2 from rfl, hzero.2.2]
      have g_all := hpre.thenDo g_abs |>.thenDo g27 |>.thenDo g28 |>.thenDo g_mid |>.thenDo g43 |>.thenDo g44
      obtain ⟨hok, hm0, hm1, hm2, hcyc⟩ := run_epilogue_3w (W := W) regions outBase hbase_lt hbase_al
        hperm0 hperm1 hperm2 g_all pc45 (by change s44.getReg .x11 = _; rw [hs44_reg]; exact hs43_a1)
        (A : Int) 0 0 hs45_x6 hs45_x29 hs45_x28 (by omega) (by omega)
      rw [hv_eq]
      refine ⟨hok, hm0, hm1, hm2, ?_, hcyc⟩
      intro idx; fin_cases idx
      · simp; exact hA_hi
      · simp
      · simp
    · have hv_eq : v = ![r0, r1, r2] := by
        dsimp [v]
        rw [ite_eq_right_iff.mpr (fun h => (hA_big h).elim),
            ite_eq_right_iff.mpr (fun h => (hzero h).elim)]
      have hr0_b := (centeredRem_mod_and_bound c0 A hA_pos hA_hi hc0).2.2
      have hr1_b := (centeredRem_mod_and_bound c1 A hA_pos hA_hi hc1).2.2
      have hr2_b := (centeredRem_mod_and_bound c2 A hA_pos hA_hi hc2).2.2
      have hr0_1 := abs_le.mp hr0_b
      have hr1_1 := abs_le.mp hr1_b
      have hr2_1 := abs_le.mp hr2_b
      have h31_nz : (s43.getReg .x31 != s43.getReg .x0) = true := by
        rw [hs43_x31, show centeredRem c2 A = r2 from rfl, show s43.getReg .x0 = 0#64 from rfl, bne_iff_ne]
        intro hor; apply hzero
        have hw0 : BitVec.ofInt 64 r0 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro idx _
          have hbit := congrArg (fun w => w.getLsbD idx) hor; simp at hbit; simp [hbit.1.1]
        have hw1 : BitVec.ofInt 64 r1 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro idx _
          have hbit := congrArg (fun w => w.getLsbD idx) hor; simp at hbit; simp [hbit.1.2]
        have hw2 : BitVec.ofInt 64 r2 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro idx _
          have hbit := congrArg (fun w => w.getLsbD idx) hor; simp at hbit; simp [hbit.2]
        refine ⟨?_, ?_, ?_⟩
        · have hti := congrArg BitVec.toInt hw0
          rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by dsimp [r0] at *; omega) (by dsimp [r0] at *; omega),
              show (0#64).toInt = 0 from rfl] at hti; exact hti
        · have hti := congrArg BitVec.toInt hw1
          rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by dsimp [r1] at *; omega) (by dsimp [r1] at *; omega),
              show (0#64).toInt = 0 from rfl] at hti; exact hti
        · have hti := congrArg BitVec.toInt hw2
          rw [BitVec.toInt_ofInt_eq_self (w := 64) (by decide) (by dsimp [r2] at *; omega) (by dsimp [r2] at *; omega),
              show (0#64).toInt = 0 from rfl] at hti; exact hti
      have pc44 : s44.pc = 0x10b4#64 := by simp [s44, execInstrBr, h31_nz, pc43, MachineState.setPC, signExtend13]
      have g_all := hpre.thenDo g_abs |>.thenDo g27 |>.thenDo g28 |>.thenDo g_mid |>.thenDo g43
      obtain ⟨hok, hm0, hm1, hm2, hcyc⟩ := run_epilogue_3w (W := W) regions outBase hbase_lt hbase_al
        hperm0 hperm1 hperm2 g_all pc44 (by rw [hs44_reg]; exact hs43_a1)
        r0 r1 r2 (by rw [hs44_reg]; exact hs43_x6) (by rw [hs44_reg]; exact hs43_x29) (by rw [hs44_reg]; exact hs43_x28)
        (by omega) (by omega)
      rw [hv_eq]
      refine ⟨hok, hm0, hm1, hm2, ?_, hcyc⟩
      intro idx; fin_cases idx <;> (simp; dsimp [r0, r1, r2] at *; omega)

/-- Abstract `k = 2` prefix + determinant block (instructions 0..2 then 51..57, 10 steps / 12 cycles). -/
private theorem step_dim2_head {s0 : State} (regions : MemoryRegions)
    (hpc : s0.pc = 0x1000#64)
    (ha0 : s0.getReg .x10 = 0x200000#64)
    (ha1 : s0.getReg .x11 = 0x200028#64)
    (ha2 : s0.getReg .x12 = 2#64)
    (ha3 : s0.getReg .x13 = 1#64)
    (ha6 : s0.getReg .x16 = 48#64)
    (hx28_0 : s0.getReg .x28 = 0#64)
    (hpermL0 : regions.permits image 0x200008 8 false = true)
    (hpermL1 : regions.permits image 0x200010 8 false = true)
    (hpermL2 : regions.permits image 0x200018 8 false = true)
    (hpermL3 : regions.permits image 0x200020 8 false = true)
    (a00 a01 a10 a11 : Int)
    (hm00 : s0.getMem 0x200008#64 = BitVec.ofInt 64 a00)
    (hm01 : s0.getMem 0x200010#64 = BitVec.ofInt 64 a01)
    (hm10 : s0.getMem 0x200018#64 = BitVec.ofInt 64 a10)
    (hm11 : s0.getMem 0x200020#64 = BitVec.ofInt 64 a11) :
    ∃ s10, GuardedRuns regions image s0 s10 10 12 ∧
      s10.pc = 0x1064#64 ∧
      s10.getReg .x11 = 0x200028#64 ∧
      s10.getReg .x6  = BitVec.ofInt 64 a00 ∧
      s10.getReg .x29 = BitVec.ofInt 64 a10 ∧
      s10.getReg .x28 = BitVec.ofInt 64 0 ∧
      s10.getReg .x7  = BitVec.ofInt 64 (a00 * a11 - a01 * a10) := by
  have sub1 : ∃ s6, GuardedRuns regions image s0 s6 6 6 ∧
      s6.pc = 0x10d8#64 ∧
      s6.getReg .x11 = 0x200028#64 ∧
      s6.getReg .x6  = BitVec.ofInt 64 a00 ∧
      s6.getReg .x7  = BitVec.ofInt 64 a11 ∧
      s6.getReg .x30 = BitVec.ofInt 64 a01 ∧
      s6.getReg .x29 = BitVec.ofInt 64 a10 ∧
      s6.getReg .x28 = 0#64 := by
    let s1 := execInstrBr s0 (.LD .x6 .x10 8)
    let s2 := execInstrBr s1 (.BEQ .x12 .x13 184)
    let s3 := execInstrBr s2 (.BNE .x16 .x0 196)
    let s4 := execInstrBr s3 (.LD .x7 .x10 32)
    let s5 := execInstrBr s4 (.LD .x30 .x10 16)
    let s6 := execInstrBr s5 (.LD .x29 .x10 24)
    have pc1 : s1.pc = 0x1004#64 := by change s0.pc + 4 = _; rw [hpc]; rfl
    have pc2 : s2.pc = 0x1008#64 := by
      have h12 : s1.getReg .x12 = 2#64 := ha2
      have h13 : s1.getReg .x13 = 1#64 := ha3
      simp [s2, execInstrBr, h12, h13, pc1, MachineState.setPC]
    have hs2_r (r : Reg) : s2.getReg r = s1.getReg r := by dsimp [s2, execInstrBr]; split <;> simp
    have pc3 : s3.pc = 0x10cc#64 := by
      have h16 : s2.getReg .x16 = 48#64 := by rw [hs2_r]; exact ha6
      simp [s3, execInstrBr, h16, pc2, MachineState.setPC, signExtend13, show s2.getReg .x0 = 0#64 from rfl]
    have hs3_r (r : Reg) : s3.getReg r = s1.getReg r := by
      have : s3.getReg r = s2.getReg r := by dsimp [s3, execInstrBr]; split <;> simp
      exact this.trans (hs2_r r)
    have hs3_m : s3.mem = s0.mem := by dsimp [s3, s2, s1, execInstrBr]; repeat' (split <;> try rfl)
    have hs3_a0 : s3.getReg .x10 = 0x200000#64 := by rw [hs3_r]; exact ha0
    have pc4 : s4.pc = 0x10d0#64 := by change s3.pc + 4 = _; rw [pc3]; rfl
    have pc5 : s5.pc = 0x10d4#64 := by change s4.pc + 4 = _; rw [pc4]; rfl
    have pc6 : s6.pc = 0x10d8#64 := by change s5.pc + 4 = _; rw [pc5]; rfl
    have hv0 : accessValid (0x200000#64 + 8#64) 8 = true := by decide
    have hv1 : accessValid (0x200000#64 + 16#64) 8 = true := by decide
    have hv2 : accessValid (0x200000#64 + 24#64) 8 = true := by decide
    have hv3 : accessValid (0x200000#64 + 32#64) 8 = true := by decide
    have g0 : GuardedRuns regions image s0 s1 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
      · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hpermL0
      · change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = some s1; rw [ha0, hv0]; rfl
    have g1 : GuardedRuns regions image s1 s2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.BEQ .x12 .x13 184)) (by decide) pc1 rfl) rfl rfl
    have g2 : GuardedRuns regions image s2 s3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BNE .x16 .x0 196)) (by decide) pc2 rfl) rfl rfl
    have g51 : GuardedRuns regions image s3 s4 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s3 51 (.base (.LD .x7 .x10 32)) (by decide) pc3 rfl)
      · change regions.permits image (s3.getReg .x10 + 32#64).toNat 8 false = true; rw [hs3_a0]; exact hpermL3
      · change (if accessValid (s3.getReg .x10 + 32#64) 8 then some s4 else none) = some s4; rw [hs3_a0, hv3]; rfl
    have g52 : GuardedRuns regions image s4 s5 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s4 52 (.base (.LD .x30 .x10 16)) (by decide) pc4 rfl)
      · change regions.permits image (s3.getReg .x10 + 16#64).toNat 8 false = true; rw [hs3_a0]; exact hpermL1
      · change (if accessValid (s3.getReg .x10 + 16#64) 8 then some s5 else none) = some s5; rw [hs3_a0, hv1]; rfl
    have g53 : GuardedRuns regions image s5 s6 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s5 53 (.base (.LD .x29 .x10 24)) (by decide) pc5 rfl)
      · change regions.permits image (s3.getReg .x10 + 24#64).toNat 8 false = true; rw [hs3_a0]; exact hpermL2
      · change (if accessValid (s3.getReg .x10 + 24#64) 8 then some s6 else none) = some s6; rw [hs3_a0, hv2]; rfl
    refine ⟨s6, g0.thenDo g1 |>.thenDo g2 |>.thenDo g51 |>.thenDo g52 |>.thenDo g53,
      pc6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s3.getReg .x11 = _; rw [hs3_r]; exact ha1
    · change s3.getReg .x6 = _; rw [hs3_r]; change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0]; exact hm00
    · change s3.mem (s3.getReg .x10 + 32#64) = _; rw [hs3_a0, hs3_m]; exact hm11
    · change s3.mem (s3.getReg .x10 + 16#64) = _; rw [hs3_a0, hs3_m]; exact hm01
    · change s3.mem (s3.getReg .x10 + 24#64) = _; rw [hs3_a0, hs3_m]; exact hm10
    · change s3.getReg .x28 = _; rw [hs3_r]; exact hx28_0

  obtain ⟨s6, gA, pc6, ha1_6, hx6_6, hx7_6, hx30_6, hx29_6, hx28_6⟩ := sub1
  let s7 := execInstrBr s6 (.MUL .x7 .x6 .x7)
  let s8 := execInstrBr s7 (.MUL .x30 .x30 .x29)
  let s9 := execInstrBr s8 (.SUB .x7 .x7 .x30)
  let s10 := execInstrBr s9 (.BEQ .x0 .x0 (-128))
  have pc7 : s7.pc = 0x10dc#64 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x10e0#64 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have pc9 : s9.pc = 0x10e4#64 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have pc10 : s10.pc = 0x1064#64 := by
    simp [s10, execInstrBr, pc9, MachineState.setPC, signExtend13, show s9.getReg .x0 = 0#64 from rfl]
  have hs10_r (r : Reg) : s10.getReg r = s9.getReg r := by
    simp [s10, execInstrBr, show s9.getReg .x0 = 0#64 from rfl]
  have g54 : GuardedRuns regions image s6 s7 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s6 54 (.base (.MUL .x7 .x6 .x7)) (by decide) pc6 rfl) rfl rfl
  have g55 : GuardedRuns regions image s7 s8 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image s7 55 (.base (.MUL .x30 .x30 .x29)) (by decide) pc7 rfl) rfl rfl
  have g56 : GuardedRuns regions image s8 s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 56 (.base (.SUB .x7 .x7 .x30)) (by decide) pc8 rfl) rfl rfl
  have g57 : GuardedRuns regions image s9 s10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s9 57 (.base (.BEQ .x0 .x0 (-128))) (by decide) pc9 rfl) rfl rfl
  refine ⟨s10, gA.thenDo g54 |>.thenDo g55 |>.thenDo g56 |>.thenDo g57,
    pc10, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs10_r]; exact ha1_6
  · rw [hs10_r]; exact hx6_6
  · rw [hs10_r]; exact hx29_6
  · rw [hs10_r]; exact hx28_6
  · rw [hs10_r]
    change (s6.getReg .x6 * s6.getReg .x7) - (s6.getReg .x30 * s6.getReg .x29) = _
    rw [hx6_6, hx7_6, hx30_6, hx29_6, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ofInt_sub]

/-- `k = 2` execution + short-vector proof (`p ∈ {2, 3}`): 12 + 35 = 47 cycles ≤ W. -/
theorem run_dim2 {p W : Nat} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (enough : 47 ≤ W)
    (basis : Basis 2) (input : RiscvDimensionInput p basis) :
    let regions := dimensionRegions p 2 image spaceBits gn gd
    let result := execute image W (riscvDimensionInitial p image basis spaceBits gn gd) (some regions)
    result.exit = .success ∧
      HermiteShortVector gn gd basis (riscvDimensionOutput p 2 gn gd result.state) ∧
      result.cycles ≤ W := by
  intro regions result
  obtain ⟨hdet, hentries⟩ := input
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have ha00 : |basis 0 0| ≤ 131071 := by
    have h := hentries 0 0; rw [hbits] at h; rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha01 : |basis 0 1| ≤ 131071 := by
    have h := hentries 0 1; rw [hbits] at h; rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha10 : |basis 1 0| ≤ 131071 := by
    have h := hentries 1 0; rw [hbits] at h; rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha11 : |basis 1 1| ≤ 131071 := by
    have h := hentries 1 1; rw [hbits] at h; rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have h00_b := abs_le.mp ha00; have h01_b := abs_le.mp ha01
  have h10_b := abs_le.mp ha10; have h11_b := abs_le.mp ha11

  set s0 := riscvDimensionInitial p image basis spaceBits gn gd
  have ha1 : s0.getReg .x11 = 0x200028#64 := by dsimp [s0]; interval_cases p <;> rfl
  have ha3 : s0.getReg .x13 = 1#64 := by dsimp [s0]; interval_cases p <;> rfl
  have ha6 : s0.getReg .x16 = 48#64 := by dsimp [s0]; interval_cases p <;> rfl
  have houtBase : riscvDimensionOutputBase p 2 = 0x200028 := by interval_cases p <;> decide
  have how : outputLimbs p gn gd = 1 := by interval_cases p <;> decide

  have hpermL0 : regions.permits image 0x200008 8 false = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermL1 : regions.permits image 0x200010 8 false = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermL2 : regions.permits image 0x200018 8 false = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermL3 : regions.permits image 0x200020 8 false = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermS0 : regions.permits image 0x200028 8 true = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermS1 : regions.permits image 0x200030 8 true = true := by dsimp [regions]; interval_cases p <;> decide
  have hpermS2 : regions.permits image 0x200038 8 true = true := by dsimp [regions]; interval_cases p <;> decide

  obtain ⟨s10, g_pre, pc10, hs10_a1, hs10_x6, hs10_x29, hs10_x28, hs10_x7'⟩ :=
    step_dim2_head regions rfl rfl ha1 rfl ha3 ha6 rfl hpermL0 hpermL1 hpermL2 hpermL3
      (basis 0 0) (basis 0 1) (basis 1 0) (basis 1 1)
      (Starter.initial_entry image basis hp2 (by omega) spaceBits gn gd 0 0)
      (Starter.initial_entry image basis hp2 (by omega) spaceBits gn gd 0 1)
      (Starter.initial_entry image basis hp2 (by omega) spaceBits gn gd 1 0)
      (Starter.initial_entry image basis hp2 (by omega) spaceBits gn gd 1 1)

  have hs10_x7 : s10.getReg .x7 = BitVec.ofInt 64 basis.det := by
    rw [Matrix.det_fin_two]; exact hs10_x7'
  have hD_bd : (-36028797018963968 : Int) ≤ basis.det ∧ basis.det ≤ 36028797018963968 := by
    rw [Matrix.det_fin_two]; constructor <;> nlinarith

  obtain ⟨hok, hm0, hm1, _, hv_bd, hcyc⟩ :=
    run_shared_tail (W := W) regions 0x200028 (by decide) (by decide)
      hpermS0 hpermS1 hpermS2 g_pre pc10 hs10_a1
      (basis 0 0) (basis 1 0) 0 basis.det ha00 ha10 (by decide) hdet hD_bd
      hs10_x6 hs10_x29 hs10_x28 hs10_x7 (by omega) (by omega)

  refine ⟨hok, ?_, hcyc⟩
  set A := basis.det.natAbs
  have hA_pos : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)
  have hr2_zero : centeredRem 0 A = 0 := centeredRem_zero A hA_pos
  set v3 : Fin 3 → Int :=
    if 262144 ≤ A then ![basis 0 0, basis 1 0, 0]
    else if centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0 ∧ centeredRem 0 A = 0
      then ![(A : Int), 0, 0]
    else ![centeredRem (basis 0 0) A, centeredRem (basis 1 0) A, centeredRem 0 A]

  have hv0_b := abs_le.mp (hv_bd 0)
  have hv1_b := abs_le.mp (hv_bd 1)
  have hout_eq : riscvDimensionOutput p 2 gn gd result.state = ![v3 0, v3 1] := by
    funext idx; fin_cases idx
    · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
      change (result.state.getMem (BitVec.ofNat 64 0x200028)).toInt = v3 0
      rw [hm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
      change (result.state.getMem (BitVec.ofNat 64 (0x200028 + 8))).toInt = v3 1
      rw [hm1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout_eq]
  by_cases hA_big : 262144 ≤ A
  · have hproj : (![v3 0, v3 1] : Vector 2) = ![basis 0 0, basis 1 0] := by
      dsimp [v3]; rw [ite_eq_left_iff.mpr (fun h => (h hA_big).elim)]; ext idx; fin_cases idx <;> rfl
    rw [hproj]; exact dim2_large_det_short hp2 hp3 basis ⟨hdet, hentries⟩ hA_big
  · have hA_hi : A ≤ 262143 := by omega
    have hproj : (![v3 0, v3 1] : Vector 2) =
        if centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0
        then ![(A : Int), 0] else ![centeredRem (basis 0 0) A, centeredRem (basis 1 0) A] := by
      have hcond : (centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0 ∧ centeredRem 0 A = 0) ↔
          (centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0) := by
        simp [hr2_zero]
      by_cases hz : centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0
      · have hz3 : centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0 ∧ centeredRem 0 A = 0 :=
          hcond.mpr hz
        have hv3_eq : v3 = ![(A : Int), 0, 0] := by
          dsimp [v3]
          rw [ite_eq_right_iff.mpr (fun h => (hA_big h).elim),
              ite_eq_left_iff.mpr (fun h => (h hz3).elim)]
        rw [hv3_eq, ite_eq_left_iff.mpr (fun h => (h hz).elim)]
        ext idx; fin_cases idx <;> rfl
      · have hz3 : ¬(centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0 ∧ centeredRem 0 A = 0) :=
          fun h => hz (hcond.mp h)
        have hv3_eq : v3 = ![centeredRem (basis 0 0) A, centeredRem (basis 1 0) A, centeredRem 0 A] := by
          dsimp [v3]
          rw [ite_eq_right_iff.mpr (fun h => (hA_big h).elim),
              ite_eq_right_iff.mpr (fun h => (hz3 h).elim)]
        rw [hv3_eq, ite_eq_right_iff.mpr (fun h => (hz h).elim)]
        ext idx; fin_cases idx <;> rfl
    rw [hproj]; exact dim2_centered_short hp2 hp3 basis ⟨hdet, hentries⟩ hA_hi

/-- Block `k = 3` loads (instructions 0..10, 11 steps / 11 cycles). -/
private theorem step_loads_3d {s0 : State} (regions : MemoryRegions)
    (hpc : s0.pc = 0x1000#64)
    (ha0 : s0.getReg .x10 = 0x200000#64)
    (ha1 : s0.getReg .x11 = 0x200050#64)
    (ha2 : s0.getReg .x12 = 3#64)
    (ha3 : s0.getReg .x13 = 1#64)
    (ha6 : s0.getReg .x16 = 0#64)
    (hp8  : regions.permits image 0x200008 8 false = true)
    (hp16 : regions.permits image 0x200010 8 false = true)
    (hp24 : regions.permits image 0x200018 8 false = true)
    (hp32 : regions.permits image 0x200020 8 false = true)
    (hp40 : regions.permits image 0x200028 8 false = true)
    (hp48 : regions.permits image 0x200030 8 false = true)
    (hp56 : regions.permits image 0x200038 8 false = true)
    (hp64 : regions.permits image 0x200040 8 false = true)
    (hp72 : regions.permits image 0x200048 8 false = true)
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Int)
    (hm00 : s0.getMem 0x200008#64 = BitVec.ofInt 64 b00)
    (hm01 : s0.getMem 0x200010#64 = BitVec.ofInt 64 b01)
    (hm02 : s0.getMem 0x200018#64 = BitVec.ofInt 64 b02)
    (hm10 : s0.getMem 0x200020#64 = BitVec.ofInt 64 b10)
    (hm11 : s0.getMem 0x200028#64 = BitVec.ofInt 64 b11)
    (hm12 : s0.getMem 0x200030#64 = BitVec.ofInt 64 b12)
    (hm20 : s0.getMem 0x200038#64 = BitVec.ofInt 64 b20)
    (hm21 : s0.getMem 0x200040#64 = BitVec.ofInt 64 b21)
    (hm22 : s0.getMem 0x200048#64 = BitVec.ofInt 64 b22) :
    ∃ s11, GuardedRuns regions image s0 s11 11 11 ∧
      s11.pc = 0x102c#64 ∧
      s11.getReg .x11 = 0x200050#64 ∧
      s11.getReg .x6  = BitVec.ofInt 64 b00 ∧
      s11.getReg .x29 = BitVec.ofInt 64 b10 ∧
      s11.getReg .x28 = BitVec.ofInt 64 b20 ∧
      s11.getReg .x17 = BitVec.ofInt 64 b01 ∧
      s11.getReg .x18 = BitVec.ofInt 64 b02 ∧
      s11.getReg .x19 = BitVec.ofInt 64 b11 ∧
      s11.getReg .x20 = BitVec.ofInt 64 b12 ∧
      s11.getReg .x21 = BitVec.ofInt 64 b21 ∧
      s11.getReg .x22 = BitVec.ofInt 64 b22 := by
  have subA1 : ∃ s3, GuardedRuns regions image s0 s3 3 3 ∧
      s3.pc = 0x100c#64 ∧ s3.mem = s0.mem ∧
      s3.getReg .x10 = 0x200000#64 ∧ s3.getReg .x11 = 0x200050#64 ∧
      s3.getReg .x6 = BitVec.ofInt 64 b00 := by
    let s1 := execInstrBr s0 (.LD .x6 .x10 8)
    let s2 := execInstrBr s1 (.BEQ .x12 .x13 184)
    let s3 := execInstrBr s2 (.BNE .x16 .x0 196)
    have pc1 : s1.pc = 0x1004#64 := by change s0.pc + 4 = _; rw [hpc]; rfl
    have pc2 : s2.pc = 0x1008#64 := by
      have h12 : s1.getReg .x12 = 3#64 := ha2
      have h13 : s1.getReg .x13 = 1#64 := ha3
      simp [s2, execInstrBr, h12, h13, pc1, MachineState.setPC]
    have hs2_r (r : Reg) : s2.getReg r = s1.getReg r := by dsimp [s2, execInstrBr]; split <;> simp
    have pc3 : s3.pc = 0x100c#64 := by
      have h16 : s2.getReg .x16 = 0#64 := by rw [hs2_r]; exact ha6
      simp [s3, execInstrBr, h16, pc2, MachineState.setPC, show s2.getReg .x0 = 0#64 from rfl]
    have hs3_r (r : Reg) : s3.getReg r = s1.getReg r := by
      have : s3.getReg r = s2.getReg r := by dsimp [s3, execInstrBr]; split <;> simp
      exact this.trans (hs2_r r)
    have hs3_m : s3.mem = s0.mem := by dsimp [s3, s2, s1, execInstrBr]; repeat' (split <;> try rfl)
    have av8 : accessValid (0x200000#64 + 8#64) 8 = true := by decide
    have g0 : GuardedRuns regions image s0 s1 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc rfl)
      · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [ha0]; exact hp8
      · change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = some s1; rw [ha0, av8]; rfl
    have g1 : GuardedRuns regions image s1 s2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.BEQ .x12 .x13 184)) (by decide) pc1 rfl) rfl rfl
    have g2 : GuardedRuns regions image s2 s3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BNE .x16 .x0 196)) (by decide) pc2 rfl) rfl rfl
    refine ⟨s3, g0.thenDo g1 |>.thenDo g2, pc3, hs3_m, ?_, ?_, ?_⟩
    · rw [hs3_r]; exact ha0
    · rw [hs3_r]; exact ha1
    · rw [hs3_r]; change s0.getMem (s0.getReg .x10 + 8#64) = _; rw [ha0]; exact hm00

  obtain ⟨s3, gA1, pc3, hs3_m, hs3_a0, hs3_a1, hs3_x6⟩ := subA1
  have subA : ∃ s6, GuardedRuns regions image s0 s6 6 6 ∧
      s6.pc = 0x1018#64 ∧ s6.mem = s0.mem ∧
      s6.getReg .x10 = 0x200000#64 ∧ s6.getReg .x11 = 0x200050#64 ∧
      s6.getReg .x6 = BitVec.ofInt 64 b00 ∧ s6.getReg .x29 = BitVec.ofInt 64 b10 ∧
      s6.getReg .x28 = BitVec.ofInt 64 b20 ∧ s6.getReg .x17 = BitVec.ofInt 64 b01 := by
    let s4 := execInstrBr s3 (.LD .x29 .x10 32)
    let s5 := execInstrBr s4 (.LD .x28 .x10 56)
    let s6 := execInstrBr s5 (.LD .x17 .x10 16)
    have pc4 : s4.pc = 0x1010#64 := by change s3.pc + 4 = _; rw [pc3]; rfl
    have pc5 : s5.pc = 0x1014#64 := by change s4.pc + 4 = _; rw [pc4]; rfl
    have pc6 : s6.pc = 0x1018#64 := by change s5.pc + 4 = _; rw [pc5]; rfl
    have av32 : accessValid (0x200000#64 + 32#64) 8 = true := by decide
    have av56 : accessValid (0x200000#64 + 56#64) 8 = true := by decide
    have av16 : accessValid (0x200000#64 + 16#64) 8 = true := by decide
    have g3 : GuardedRuns regions image s3 s4 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x29 .x10 32)) (by decide) pc3 rfl)
      · change regions.permits image (s3.getReg .x10 + 32#64).toNat 8 false = true; rw [hs3_a0]; exact hp32
      · change (if accessValid (s3.getReg .x10 + 32#64) 8 then some s4 else none) = some s4; rw [hs3_a0, av32]; rfl
    have g4 : GuardedRuns regions image s4 s5 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x28 .x10 56)) (by decide) pc4 rfl)
      · change regions.permits image (s3.getReg .x10 + 56#64).toNat 8 false = true; rw [hs3_a0]; exact hp56
      · change (if accessValid (s3.getReg .x10 + 56#64) 8 then some s5 else none) = some s5; rw [hs3_a0, av56]; rfl
    have g5 : GuardedRuns regions image s5 s6 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.LD .x17 .x10 16)) (by decide) pc5 rfl)
      · change regions.permits image (s3.getReg .x10 + 16#64).toNat 8 false = true; rw [hs3_a0]; exact hp16
      · change (if accessValid (s3.getReg .x10 + 16#64) 8 then some s6 else none) = some s6; rw [hs3_a0, av16]; rfl
    refine ⟨s6, gA1.thenDo g3 |>.thenDo g4 |>.thenDo g5, pc6, hs3_m, hs3_a0, hs3_a1, hs3_x6, ?_, ?_, ?_⟩
    · change s3.mem (s3.getReg .x10 + 32#64) = _; rw [hs3_a0, hs3_m]; exact hm10
    · change s3.mem (s3.getReg .x10 + 56#64) = _; rw [hs3_a0, hs3_m]; exact hm20
    · change s3.mem (s3.getReg .x10 + 16#64) = _; rw [hs3_a0, hs3_m]; exact hm01

  obtain ⟨s6, gA, pc6, hs6_m, hs6_a0, hs6_a1, hs6_x6, hs6_x29, hs6_x28, hs6_x17⟩ := subA
  let s7 := execInstrBr s6 (.LD .x18 .x10 24)
  let s8 := execInstrBr s7 (.LD .x19 .x10 40)
  let s9 := execInstrBr s8 (.LD .x20 .x10 48)
  let s10 := execInstrBr s9 (.LD .x21 .x10 64)
  let s11 := execInstrBr s10 (.LD .x22 .x10 72)
  have pc7 : s7.pc = 0x101c#64 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have pc8 : s8.pc = 0x1020#64 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have pc9 : s9.pc = 0x1024#64 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have pc10 : s10.pc = 0x1028#64 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have pc11 : s11.pc = 0x102c#64 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have av24 : accessValid (0x200000#64 + 24#64) 8 = true := by decide
  have av40 : accessValid (0x200000#64 + 40#64) 8 = true := by decide
  have av48 : accessValid (0x200000#64 + 48#64) 8 = true := by decide
  have av64 : accessValid (0x200000#64 + 64#64) 8 = true := by decide
  have av72 : accessValid (0x200000#64 + 72#64) 8 = true := by decide
  have g6 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.LD .x18 .x10 24)) (by decide) pc6 rfl)
    · change regions.permits image (s6.getReg .x10 + 24#64).toNat 8 false = true; rw [hs6_a0]; exact hp24
    · change (if accessValid (s6.getReg .x10 + 24#64) 8 then some s7 else none) = some s7; rw [hs6_a0, av24]; rfl
  have g7 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.LD .x19 .x10 40)) (by decide) pc7 rfl)
    · change regions.permits image (s6.getReg .x10 + 40#64).toNat 8 false = true; rw [hs6_a0]; exact hp40
    · change (if accessValid (s6.getReg .x10 + 40#64) 8 then some s8 else none) = some s8; rw [hs6_a0, av40]; rfl
  have g8 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.LD .x20 .x10 48)) (by decide) pc8 rfl)
    · change regions.permits image (s6.getReg .x10 + 48#64).toNat 8 false = true; rw [hs6_a0]; exact hp48
    · change (if accessValid (s6.getReg .x10 + 48#64) 8 then some s9 else none) = some s9; rw [hs6_a0, av48]; rfl
  have g9 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.LD .x21 .x10 64)) (by decide) pc9 rfl)
    · change regions.permits image (s6.getReg .x10 + 64#64).toNat 8 false = true; rw [hs6_a0]; exact hp64
    · change (if accessValid (s6.getReg .x10 + 64#64) 8 then some s10 else none) = some s10; rw [hs6_a0, av64]; rfl
  have g10 : GuardedRuns regions image s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.LD .x22 .x10 72)) (by decide) pc10 rfl)
    · change regions.permits image (s6.getReg .x10 + 72#64).toNat 8 false = true; rw [hs6_a0]; exact hp72
    · change (if accessValid (s6.getReg .x10 + 72#64) 8 then some s11 else none) = some s11; rw [hs6_a0, av72]; rfl
  refine ⟨s11, gA.thenDo g6 |>.thenDo g7 |>.thenDo g8 |>.thenDo g9 |>.thenDo g10,
    pc11, hs6_a1, hs6_x6, hs6_x29, hs6_x28, hs6_x17, ?_, ?_, ?_, ?_, ?_⟩
  · change s6.mem (s6.getReg .x10 + 24#64) = _; rw [hs6_a0, hs6_m]; exact hm02
  · change s6.mem (s6.getReg .x10 + 40#64) = _; rw [hs6_a0, hs6_m]; exact hm11
  · change s6.mem (s6.getReg .x10 + 48#64) = _; rw [hs6_a0, hs6_m]; exact hm12
  · change s6.mem (s6.getReg .x10 + 64#64) = _; rw [hs6_a0, hs6_m]; exact hm21
  · change s6.mem (s6.getReg .x10 + 72#64) = _; rw [hs6_a0, hs6_m]; exact hm22

/-- Block `k = 3` determinant (instructions 11..24, 14 steps / 23 cycles). -/
private theorem step_det_3d {s11 : State} (regions : MemoryRegions)
    (hpc : s11.pc = 0x102c#64)
    (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Int)
    (hx6  : s11.getReg .x6  = BitVec.ofInt 64 b00)
    (hx29 : s11.getReg .x29 = BitVec.ofInt 64 b10)
    (hx28 : s11.getReg .x28 = BitVec.ofInt 64 b20)
    (hx17 : s11.getReg .x17 = BitVec.ofInt 64 b01)
    (hx18 : s11.getReg .x18 = BitVec.ofInt 64 b02)
    (hx19 : s11.getReg .x19 = BitVec.ofInt 64 b11)
    (hx20 : s11.getReg .x20 = BitVec.ofInt 64 b12)
    (hx21 : s11.getReg .x21 = BitVec.ofInt 64 b21)
    (hx22 : s11.getReg .x22 = BitVec.ofInt 64 b22) :
    ∃ s25, GuardedRuns regions image s11 s25 14 23 ∧
      s25.pc = 0x1064#64 ∧
      s25.getReg .x11 = s11.getReg .x11 ∧
      s25.getReg .x6  = BitVec.ofInt 64 b00 ∧
      s25.getReg .x29 = BitVec.ofInt 64 b10 ∧
      s25.getReg .x28 = BitVec.ofInt 64 b20 ∧
      s25.getReg .x7  = BitVec.ofInt 64
        (b00 * (b11 * b22 - b12 * b21) - b10 * (b01 * b22 - b02 * b21) + b20 * (b01 * b12 - b02 * b11)) := by
  have sub1 : ∃ s15, GuardedRuns regions image s11 s15 4 7 ∧
      s15.pc = 0x103c#64 ∧ s15.getReg .x11 = s11.getReg .x11 ∧
      s15.getReg .x6 = BitVec.ofInt 64 b00 ∧ s15.getReg .x29 = BitVec.ofInt 64 b10 ∧
      s15.getReg .x28 = BitVec.ofInt 64 b20 ∧ s15.getReg .x17 = BitVec.ofInt 64 b01 ∧
      s15.getReg .x18 = BitVec.ofInt 64 b02 ∧ s15.getReg .x19 = BitVec.ofInt 64 b11 ∧
      s15.getReg .x20 = BitVec.ofInt 64 b12 ∧ s15.getReg .x21 = BitVec.ofInt 64 b21 ∧
      s15.getReg .x22 = BitVec.ofInt 64 b22 ∧
      s15.getReg .x7 = BitVec.ofInt 64 (b00 * (b11 * b22 - b12 * b21)) := by
    let s12 := execInstrBr s11 (.MUL .x23 .x19 .x22)
    let s13 := execInstrBr s12 (.MUL .x24 .x20 .x21)
    let s14 := execInstrBr s13 (.SUB .x23 .x23 .x24)
    let s15 := execInstrBr s14 (.MUL .x7 .x6 .x23)
    have pc12 : s12.pc = 0x1030#64 := by change s11.pc + 4 = _; rw [hpc]; rfl
    have pc13 : s13.pc = 0x1034#64 := by change s12.pc + 4 = _; rw [pc12]; rfl
    have pc14 : s14.pc = 0x1038#64 := by change s13.pc + 4 = _; rw [pc13]; rfl
    have pc15 : s15.pc = 0x103c#64 := by change s14.pc + 4 = _; rw [pc14]; rfl
    have g11 : GuardedRuns regions image s11 s12 1 2 := GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.MUL .x23 .x19 .x22)) (by decide) hpc rfl) rfl rfl
    have g12 : GuardedRuns regions image s12 s13 1 2 := GuardedRuns.ordinary (fetch_of_code image s12 12 (.base (.MUL .x24 .x20 .x21)) (by decide) pc12 rfl) rfl rfl
    have g13 : GuardedRuns regions image s13 s14 1 1 := GuardedRuns.ordinary (fetch_of_code image s13 13 (.base (.SUB .x23 .x23 .x24)) (by decide) pc13 rfl) rfl rfl
    have g14 : GuardedRuns regions image s14 s15 1 2 := GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.MUL .x7 .x6 .x23)) (by decide) pc14 rfl) rfl rfl
    refine ⟨s15, g11.thenDo g12 |>.thenDo g13 |>.thenDo g14,
      pc15, rfl, hx6, hx29, hx28, hx17, hx18, hx19, hx20, hx21, hx22, ?_⟩
    change s11.getReg .x6 * ((s11.getReg .x19 * s11.getReg .x22) - (s11.getReg .x20 * s11.getReg .x21)) = _
    rw [hx6, hx19, hx22, hx20, hx21, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ofInt_sub, ← BitVec.ofInt_mul]

  obtain ⟨s15, gd1, pc15, ha1_15, hx6_15, hx29_15, hx28_15, hx17_15, hx18_15, hx19_15, hx20_15, hx21_15, hx22_15, hx7_15⟩ := sub1
  have sub2 : ∃ s20, GuardedRuns regions image s15 s20 5 8 ∧
      s20.pc = 0x1050#64 ∧ s20.getReg .x11 = s15.getReg .x11 ∧
      s20.getReg .x6 = BitVec.ofInt 64 b00 ∧ s20.getReg .x29 = BitVec.ofInt 64 b10 ∧
      s20.getReg .x28 = BitVec.ofInt 64 b20 ∧ s20.getReg .x17 = BitVec.ofInt 64 b01 ∧
      s20.getReg .x18 = BitVec.ofInt 64 b02 ∧ s20.getReg .x19 = BitVec.ofInt 64 b11 ∧
      s20.getReg .x20 = BitVec.ofInt 64 b12 ∧
      s20.getReg .x7 = BitVec.ofInt 64 (b00 * (b11 * b22 - b12 * b21) - b10 * (b01 * b22 - b02 * b21)) := by
    let s16 := execInstrBr s15 (.MUL .x23 .x17 .x22)
    let s17 := execInstrBr s16 (.MUL .x24 .x18 .x21)
    let s18 := execInstrBr s17 (.SUB .x23 .x23 .x24)
    let s19 := execInstrBr s18 (.MUL .x23 .x29 .x23)
    let s20 := execInstrBr s19 (.SUB .x7 .x7 .x23)
    have pc16 : s16.pc = 0x1040#64 := by change s15.pc + 4 = _; rw [pc15]; rfl
    have pc17 : s17.pc = 0x1044#64 := by change s16.pc + 4 = _; rw [pc16]; rfl
    have pc18 : s18.pc = 0x1048#64 := by change s17.pc + 4 = _; rw [pc17]; rfl
    have pc19 : s19.pc = 0x104c#64 := by change s18.pc + 4 = _; rw [pc18]; rfl
    have pc20 : s20.pc = 0x1050#64 := by change s19.pc + 4 = _; rw [pc19]; rfl
    have g15 : GuardedRuns regions image s15 s16 1 2 := GuardedRuns.ordinary (fetch_of_code image s15 15 (.base (.MUL .x23 .x17 .x22)) (by decide) pc15 rfl) rfl rfl
    have g16 : GuardedRuns regions image s16 s17 1 2 := GuardedRuns.ordinary (fetch_of_code image s16 16 (.base (.MUL .x24 .x18 .x21)) (by decide) pc16 rfl) rfl rfl
    have g17 : GuardedRuns regions image s17 s18 1 1 := GuardedRuns.ordinary (fetch_of_code image s17 17 (.base (.SUB .x23 .x23 .x24)) (by decide) pc17 rfl) rfl rfl
    have g18 : GuardedRuns regions image s18 s19 1 2 := GuardedRuns.ordinary (fetch_of_code image s18 18 (.base (.MUL .x23 .x29 .x23)) (by decide) pc18 rfl) rfl rfl
    have g19 : GuardedRuns regions image s19 s20 1 1 := GuardedRuns.ordinary (fetch_of_code image s19 19 (.base (.SUB .x7 .x7 .x23)) (by decide) pc19 rfl) rfl rfl
    refine ⟨s20, g15.thenDo g16 |>.thenDo g17 |>.thenDo g18 |>.thenDo g19,
      pc20, rfl, hx6_15, hx29_15, hx28_15, hx17_15, hx18_15, hx19_15, hx20_15, ?_⟩
    change s15.getReg .x7 - (s15.getReg .x29 * ((s15.getReg .x17 * s15.getReg .x22) - (s15.getReg .x18 * s15.getReg .x21))) = _
    rw [hx7_15, hx29_15, hx17_15, hx22_15, hx18_15, hx21_15, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ofInt_sub, ← BitVec.ofInt_mul, ofInt_sub]

  obtain ⟨s20, gd2, pc20, ha1_20, hx6_20, hx29_20, hx28_20, hx17_20, hx18_20, hx19_20, hx20_20, hx7_20⟩ := sub2
  let s21 := execInstrBr s20 (.MUL .x23 .x17 .x20)
  let s22 := execInstrBr s21 (.MUL .x24 .x18 .x19)
  let s23 := execInstrBr s22 (.SUB .x23 .x23 .x24)
  let s24 := execInstrBr s23 (.MUL .x23 .x28 .x23)
  let s25 := execInstrBr s24 (.ADD .x7 .x7 .x23)
  have pc21 : s21.pc = 0x1054#64 := by change s20.pc + 4 = _; rw [pc20]; rfl
  have pc22 : s22.pc = 0x1058#64 := by change s21.pc + 4 = _; rw [pc21]; rfl
  have pc23 : s23.pc = 0x105c#64 := by change s22.pc + 4 = _; rw [pc22]; rfl
  have pc24 : s24.pc = 0x1060#64 := by change s23.pc + 4 = _; rw [pc23]; rfl
  have pc25 : s25.pc = 0x1064#64 := by change s24.pc + 4 = _; rw [pc24]; rfl
  have g20 : GuardedRuns regions image s20 s21 1 2 := GuardedRuns.ordinary (fetch_of_code image s20 20 (.base (.MUL .x23 .x17 .x20)) (by decide) pc20 rfl) rfl rfl
  have g21 : GuardedRuns regions image s21 s22 1 2 := GuardedRuns.ordinary (fetch_of_code image s21 21 (.base (.MUL .x24 .x18 .x19)) (by decide) pc21 rfl) rfl rfl
  have g22 : GuardedRuns regions image s22 s23 1 1 := GuardedRuns.ordinary (fetch_of_code image s22 22 (.base (.SUB .x23 .x23 .x24)) (by decide) pc22 rfl) rfl rfl
  have g23 : GuardedRuns regions image s23 s24 1 2 := GuardedRuns.ordinary (fetch_of_code image s23 23 (.base (.MUL .x23 .x28 .x23)) (by decide) pc23 rfl) rfl rfl
  have g24 : GuardedRuns regions image s24 s25 1 1 := GuardedRuns.ordinary (fetch_of_code image s24 24 (.base (.ADD .x7 .x7 .x23)) (by decide) pc24 rfl) rfl rfl
  refine ⟨s25, gd1.thenDo gd2 |>.thenDo g20 |>.thenDo g21 |>.thenDo g22 |>.thenDo g23 |>.thenDo g24,
    pc25, ha1_20.trans ha1_15, hx6_20, hx29_20, hx28_20, ?_⟩
  change s20.getReg .x7 + (s20.getReg .x28 * ((s20.getReg .x17 * s20.getReg .x20) - (s20.getReg .x18 * s20.getReg .x19))) = _
  rw [hx7_20, hx28_20, hx17_20, hx20_20, hx18_20, hx19_20, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul, ofInt_sub, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]

/-- `k = 3` execution + short-vector proof (`p = 3`): 11 + 23 + 35 = 69 cycles ≤ W. -/
theorem run_dim3 {W : Nat} (enough : 69 ≤ W)
    (basis : Basis 3) (input : RiscvDimensionInput 3 basis) :
    let regions := dimensionRegions 3 3 image spaceBits gn gd
    let result := execute image W (riscvDimensionInitial 3 image basis spaceBits gn gd) (some regions)
    result.exit = .success ∧
      HermiteShortVector gn gd basis (riscvDimensionOutput 3 3 gn gd result.state) ∧
      result.cycles ≤ W := by
  intro regions result
  obtain ⟨hdet, hentries⟩ := input
  have hbits : riscvDimensionEntryBits 3 = 17 := rfl
  have hbd (i j : Fin 3) : |basis i j| ≤ 131071 := by
    have h := hentries i j; rw [hbits] at h; rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h

  have hp8  : regions.permits image 0x200008 8 false = true := by dsimp [regions]; decide
  have hp16 : regions.permits image 0x200010 8 false = true := by dsimp [regions]; decide
  have hp24 : regions.permits image 0x200018 8 false = true := by dsimp [regions]; decide
  have hp32 : regions.permits image 0x200020 8 false = true := by dsimp [regions]; decide
  have hp40 : regions.permits image 0x200028 8 false = true := by dsimp [regions]; decide
  have hp48 : regions.permits image 0x200030 8 false = true := by dsimp [regions]; decide
  have hp56 : regions.permits image 0x200038 8 false = true := by dsimp [regions]; decide
  have hp64 : regions.permits image 0x200040 8 false = true := by dsimp [regions]; decide
  have hp72 : regions.permits image 0x200048 8 false = true := by dsimp [regions]; decide
  have hpermS0 : regions.permits image 0x200050 8 true = true := by dsimp [regions]; decide
  have hpermS1 : regions.permits image 0x200058 8 true = true := by dsimp [regions]; decide
  have hpermS2 : regions.permits image 0x200060 8 true = true := by dsimp [regions]; decide

  obtain ⟨s11, gL, pc11, hs11_a1, hx6, hx29, hx28, hx17, hx18, hx19, hx20, hx21, hx22⟩ :=
    step_loads_3d regions rfl rfl rfl rfl rfl rfl hp8 hp16 hp24 hp32 hp40 hp48 hp56 hp64 hp72
      (basis 0 0) (basis 0 1) (basis 0 2)
      (basis 1 0) (basis 1 1) (basis 1 2)
      (basis 2 0) (basis 2 1) (basis 2 2)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 0 0)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 0 1)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 0 2)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 1 0)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 1 1)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 1 2)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 2 0)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 2 1)
      (Starter.initial_entry image basis le_rfl (by decide) spaceBits gn gd 2 2)

  obtain ⟨s25, gD, pc25, hs25_a1', hs25_x6, hs25_x29, hs25_x28, hs25_x7'⟩ :=
    step_det_3d regions pc11
      (basis 0 0) (basis 0 1) (basis 0 2)
      (basis 1 0) (basis 1 1) (basis 1 2)
      (basis 2 0) (basis 2 1) (basis 2 2)
      hx6 hx29 hx28 hx17 hx18 hx19 hx20 hx21 hx22

  have hdet_cof : basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) -
      basis 1 0 * (basis 0 1 * basis 2 2 - basis 0 2 * basis 2 1) +
      basis 2 0 * (basis 0 1 * basis 1 2 - basis 0 2 * basis 1 1) = basis.det := by
    rw [Matrix.det_fin_three]; ring
  have hs25_x7 : s25.getReg .x7 = BitVec.ofInt 64 basis.det := by rw [← hdet_cof]; exact hs25_x7'
  have hs25_a1 : s25.getReg .x11 = BitVec.ofNat 64 0x200050 := hs25_a1'.trans hs11_a1

  have hD_bd : (-36028797018963968 : Int) ≤ basis.det ∧ basis.det ≤ 36028797018963968 := by
    rw [← hdet_cof]
    have b00 := abs_le.mp (hbd 0 0); have b01 := abs_le.mp (hbd 0 1); have b02 := abs_le.mp (hbd 0 2)
    have b10 := abs_le.mp (hbd 1 0); have b11 := abs_le.mp (hbd 1 1); have b12 := abs_le.mp (hbd 1 2)
    have b20 := abs_le.mp (hbd 2 0); have b21 := abs_le.mp (hbd 2 1); have b22 := abs_le.mp (hbd 2 2)
    have m0 : |(basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1)| ≤ 2 * 131071 ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have m1 : |(basis 0 1 * basis 2 2 - basis 0 2 * basis 2 1)| ≤ 2 * 131071 ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have m2 : |(basis 0 1 * basis 1 2 - basis 0 2 * basis 1 1)| ≤ 2 * 131071 ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have m0b := abs_le.mp m0; have m1b := abs_le.mp m1; have m2b := abs_le.mp m2
    constructor <;> nlinarith

  obtain ⟨hok, hm0, hm1, hm2, hv_bd, hcyc⟩ :=
    run_shared_tail (W := W) regions 0x200050 (by decide) (by decide)
      hpermS0 hpermS1 hpermS2 (gL.thenDo gD) pc25 hs25_a1
      (basis 0 0) (basis 1 0) (basis 2 0) basis.det (hbd 0 0) (hbd 1 0) (hbd 2 0) hdet hD_bd
      hs25_x6 hs25_x29 hs25_x28 hs25_x7 (by omega) (by omega)

  refine ⟨hok, ?_, hcyc⟩
  set A := basis.det.natAbs
  set v3 : Fin 3 → Int :=
    if 262144 ≤ A then ![basis 0 0, basis 1 0, basis 2 0]
    else if centeredRem (basis 0 0) A = 0 ∧ centeredRem (basis 1 0) A = 0 ∧ centeredRem (basis 2 0) A = 0
      then ![(A : Int), 0, 0]
    else ![centeredRem (basis 0 0) A, centeredRem (basis 1 0) A, centeredRem (basis 2 0) A]

  have how : outputLimbs 3 gn gd = 1 := by decide
  have houtBase : riscvDimensionOutputBase 3 3 = 0x200050 := by decide
  have hv0_b := abs_le.mp (hv_bd 0)
  have hv1_b := abs_le.mp (hv_bd 1)
  have hv2_b := abs_le.mp (hv_bd 2)
  have hout_eq : riscvDimensionOutput 3 3 gn gd result.state = v3 := by
    funext idx; fin_cases idx
    · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
      change (result.state.getMem (BitVec.ofNat 64 0x200050)).toInt = v3 0
      rw [hm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
      change (result.state.getMem (BitVec.ofNat 64 (0x200050 + 8))).toInt = v3 1
      rw [hm1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, houtBase]
      change (result.state.getMem (BitVec.ofNat 64 (0x200050 + 16))).toInt = v3 2
      rw [hm2]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hout_eq]
  by_cases hA_big : 262144 ≤ A
  · dsimp [v3]; rw [ite_eq_left_iff.mpr (fun h => (h hA_big).elim)]
    exact dim3_large_det_short basis ⟨hdet, hentries⟩ hA_big
  · dsimp [v3]; rw [ite_eq_right_iff.mpr (fun h => (hA_big h).elim)]
    exact dim3_centered_short basis ⟨hdet, hentries⟩ (by omega)

end HermiteSVP.CenteredMod3D
