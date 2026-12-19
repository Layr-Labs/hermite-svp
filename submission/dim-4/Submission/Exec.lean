import Submission.Program
import Submission.Init
import Submission.Arith
import Submission.Short

set_option maxRecDepth 200000

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Arith Short

private theorem mk_cycles_le {st : State} {ex : Exit} {c W : Nat} (h : c ≤ W) :
    ({ exit := ex, state := st, cycles := c } : Execution).cycles ≤ W := h

/-! ### Reusable helpers for decoding, layout permissions, and stores -/

theorem entry_bound_of_pos {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (B : Basis k)
    (input : RiscvDimensionInput p B) (i j : Fin k) : |B i j| ≤ 131071 := by
  have he : riscvDimensionEntryBits p = 17 := by
    change (p ⌈/⌉ 4) + 16 = 17
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have h := input.2 i j
  rw [he] at h
  rw [← Int.natCast_natAbs]
  omega

theorem inputLimbs_one {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) : inputLimbs p = 1 := by
  have he : riscvDimensionEntryBits p = 17 := by
    change (p ⌈/⌉ 4) + 16 = 17
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  simp only [inputLimbs, he, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]

theorem outputLimbs_one {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    outputLimbs p 11586 1 = 1 := by
  have he : riscvDimensionEntryBits p = 17 := by
    change (p ⌈/⌉ 4) + 16 = 17
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hc : (11586 ⌈/⌉ 1).log2 + 1 = 14 := by decide
  unfold outputLimbs
  dsimp only
  rw [he, hc]
  decide

theorem outBase_eq {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    riscvDimensionOutputBase p k = 2097152 + 8 * (1 + k * k) := by
  simp [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, inputLimbs_one hp1 hp4]

private theorem usable_in {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hk : k ≤ 4) (idx : Nat)
    (hidx1 : 1 ≤ idx) (hidx2 : idx ≤ k * k) :
    usable (dimensionRegions p k image 8544 11586 1) image (BitVec.ofNat 64 (2097152 + 8 * idx)) false := by
  have hil := inputLimbs_one hp1 hp4
  have hol := outputLimbs_one hp1 hp4
  have hkk : k * k ≤ 16 := Nat.mul_le_mul hk hk
  have ha : (BitVec.ofNat 64 (2097152 + 8 * idx)).toNat = 2097152 + 8 * idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp only [MemoryRegions.permits, dimensionRegions, regionContains, inputBytes, hil,
      DIMENSION_INPUT_BASE, ha, Nat.mul_one, decide_eq_true_eq]
    have : 2097152 ≤ 2097152 + 8 * idx ∧ 2097152 + 8 * idx + 8 ≤ 2097152 + 8 * (1 + k * k) := by omega
    simp [this]
  · simp only [accessValid, rangeValid, MEMORY_BYTES, ha, Bool.and_eq_true, decide_eq_true_eq]
    omega

private theorem usable_out {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hk : k ≤ 4) (row : Nat)
    (hrow : row < k) :
    usable (dimensionRegions p k image 8544 11586 1) image
      (BitVec.ofNat 64 (2097152 + 8 * (1 + k * k)) + BitVec.ofNat 64 (8 * row)) true := by
  have hil := inputLimbs_one hp1 hp4
  have hol := outputLimbs_one hp1 hp4
  have hkk : k * k ≤ 16 := Nat.mul_le_mul hk hk
  have hadd : BitVec.ofNat 64 (2097152 + 8 * (1 + k * k)) + BitVec.ofNat 64 (8 * row) =
      BitVec.ofNat 64 (2097152 + 8 * (1 + k * k) + 8 * row) := by
    rw [← BitVec.ofNat_add]
  rw [hadd]
  have ha : (BitVec.ofNat 64 (2097152 + 8 * (1 + k * k) + 8 * row)).toNat =
      2097152 + 8 * (1 + k * k) + 8 * row := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp only [MemoryRegions.permits, dimensionRegions, regionContains, riscvDimensionOutputBase,
      inputBytes, outputBytes, hil, hol, DIMENSION_INPUT_BASE, ha, Nat.mul_one, decide_eq_true_eq]
    have h1 : 2097152 + 8 * (1 + k * k) ≤ 2097152 + 8 * (1 + k * k) + 8 * row ∧
        2097152 + 8 * (1 + k * k) + 8 * row + 8 ≤ 2097152 + 8 * (1 + k * k) + 8 * k := by omega
    simp [h1]
  · simp only [accessValid, rangeValid, MEMORY_BYTES, ha, Bool.and_eq_true, decide_eq_true_eq]
    omega

private theorem sd_state (s : State) (rs : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD .x11 rs off)).pc = s.pc + 4 ∧
    (∀ r, (execInstrBr s (.SD .x11 rs off)).getReg r = s.getReg r) ∧
    (∀ a, (execInstrBr s (.SD .x11 rs off)).getMem a =
      if a = s.getReg .x11 + signExtend12 off then s.getReg rs else s.getMem a) := by
  refine ⟨rfl, fun r => rfl, fun a => ?_⟩
  simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem]

private theorem bne_state (s : State) (a b : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE a b off)).pc =
      (if s.getReg a ≠ s.getReg b then s.pc + signExtend13 off else s.pc + 4) ∧
    (∀ r, (execInstrBr s (.BNE a b off)).getReg r = s.getReg r) ∧
    (∀ x, (execInstrBr s (.BNE a b off)).getMem x = s.getMem x) := by
  constructor
  · simp only [execInstrBr, bne_iff_ne]
    split <;> rfl
  · constructor <;> (intro r; dsimp only [execInstrBr]; split <;> rfl)

private theorem beq_state (s : State) (a b : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ a b off)).pc =
      (if s.getReg a = s.getReg b then s.pc + signExtend13 off else s.pc + 4) ∧
    (∀ r, (execInstrBr s (.BEQ a b off)).getReg r = s.getReg r) ∧
    (∀ x, (execInstrBr s (.BEQ a b off)).getMem x = s.getMem x) := by
  constructor
  · simp only [execInstrBr, beq_iff_eq]
    split <;> rfl
  · constructor <;> (intro r; dsimp only [execInstrBr]; split <;> rfl)

/-! ### Symbolic register results of each straight-line segment -/

private theorem eval_d0 (m : Word → Word) (f : Reg → Word) :
    let g := seg_d0.foldl (evalI m) f
    g .x5 = f .x0 + 4#64 ∧ g .x10 = f .x10 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 := by
  simp [seg_d0, evalI, upd, signExtend12]

private theorem eval_o1a (m : Word → Word) (f : Reg → Word) :
    let g := seg_o1a.foldl (evalI m) f
    g .x5 = f .x0 + 3#64 ∧ g .x10 = f .x10 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 := by
  simp [seg_o1a, evalI, upd, signExtend12]

private theorem eval_o1b (m : Word → Word) (f : Reg → Word) :
    let g := seg_o1b.foldl (evalI m) f
    g .x5 = f .x0 + 2#64 ∧ g .x10 = f .x10 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 := by
  simp [seg_o1b, evalI, upd, signExtend12]

private theorem eval_k1a (m : Word → Word) (f : Reg → Word) (hx10 : f .x10 = 2097152#64) :
    let g := seg_k1a.foldl (evalI m) f
    g .x6 = m 2097160#64 ∧ g .x11 = f .x11 ∧ g .x0 = f .x0 := by
  simp [seg_k1a, evalI, upd, hx10, signExtend12]

private theorem eval_k1b (m : Word → Word) (f : Reg → Word) (hx0 : f .x0 = 0#64) :
    let g := seg_k1b.foldl (evalI m) f
    g .x5 = 1#64 ∧ g .x10 = 0#64 := by
  simp [seg_k1b, evalI, upd, hx0, signExtend12]

private theorem eval_a2 (m : Word → Word) (f : Reg → Word) (hx10 : f .x10 = 2097152#64) :
    let g := seg_a2.foldl (evalI m) f
    g .x6 = m 2097160#64 ∧ g .x12 = m 2097176#64 ∧
    g .x1 = minor (m 2097160#64) (m 2097184#64) (m 2097168#64) (m 2097176#64) ∧
    g .x11 = f .x11 ∧ g .x0 = f .x0 := by
  simp [seg_a2, evalI, upd, hx10, minor, signExtend12]

private theorem eval_b2 (m : Word → Word) (f : Reg → Word) (hx0 : f .x0 = 0#64) :
    let g := seg_b2.foldl (evalI m) f
    g .x5 = 1#64 ∧ g .x10 = 0#64 ∧ g .x0 = 0#64 ∧
    g .x1 = f .x1 ∧ g .x6 = f .x6 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 ∧
    g .x7 = (if BitVec.ult (BitVec.sshiftRight (f .x1) 18 + 1#64) 2#64 then 1#64 else 0#64) := by
  simp [seg_b2, evalI, upd, hx0, signExtend12]

private theorem eval_a3 (m : Word → Word) (f : Reg → Word) (hx10 : f .x10 = 2097152#64) :
    let g := seg_a3.foldl (evalI m) f
    g .x6 = m 2097160#64 ∧ g .x12 = m 2097184#64 ∧ g .x15 = m 2097208#64 ∧
    g .x1 = det3Word (m 2097160#64) (m 2097168#64) (m 2097176#64)
                     (m 2097184#64) (m 2097192#64) (m 2097200#64)
                     (m 2097208#64) (m 2097216#64) (m 2097224#64) ∧
    g .x11 = f .x11 ∧ g .x0 = f .x0 := by
  simp [seg_a3, evalI, upd, hx10, det3Word, minor, signExtend12]

private theorem eval_b3 (m : Word → Word) (f : Reg → Word) (hx0 : f .x0 = 0#64) :
    let g := seg_b3.foldl (evalI m) f
    g .x5 = 1#64 ∧ g .x10 = 0#64 ∧ g .x0 = 0#64 ∧
    g .x1 = f .x1 ∧ g .x6 = f .x6 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 ∧ g .x15 = f .x15 ∧
    g .x7 = (if BitVec.ult (BitVec.sshiftRight (f .x1) 18 + 1#64) 2#64 then 1#64 else 0#64) := by
  simp [seg_b3, evalI, upd, hx0, signExtend12]

private theorem eval_a4_part1 (m : Word → Word) (f : Reg → Word) (hx10 : f .x10 = 2097152#64) :
    let g := (seg_a4.take 34).foldl (evalI m) f
    g .x6 = m 2097160#64 ∧ g .x12 = m 2097192#64 ∧
    g .x16 = minor (m 2097160#64) (m 2097200#64) (m 2097168#64) (m 2097192#64) ∧
    g .x17 = minor (m 2097176#64) (m 2097192#64) (m 2097160#64) (m 2097208#64) ∧
    g .x18 = minor (m 2097160#64) (m 2097216#64) (m 2097184#64) (m 2097192#64) ∧
    g .x19 = minor (m 2097168#64) (m 2097208#64) (m 2097176#64) (m 2097200#64) ∧
    g .x20 = minor (m 2097184#64) (m 2097200#64) (m 2097168#64) (m 2097216#64) ∧
    g .x21 = minor (m 2097176#64) (m 2097216#64) (m 2097184#64) (m 2097208#64) ∧
    g .x22 = m 2097224#64 ∧ g .x23 = m 2097232#64 ∧ g .x24 = m 2097240#64 ∧ g .x25 = m 2097248#64 ∧
    g .x26 = m 2097256#64 ∧ g .x27 = m 2097264#64 ∧ g .x30 = m 2097272#64 ∧ g .x31 = m 2097280#64 ∧
    g .x11 = f .x11 ∧ g .x0 = f .x0 := by
  have h1 : (2097152#64 : Word) + signExtend12 8 = 2097160#64 := by decide
  have h2 : (2097152#64 : Word) + signExtend12 16 = 2097168#64 := by decide
  have h3 : (2097152#64 : Word) + signExtend12 24 = 2097176#64 := by decide
  have h4 : (2097152#64 : Word) + signExtend12 32 = 2097184#64 := by decide
  have h5 : (2097152#64 : Word) + signExtend12 40 = 2097192#64 := by decide
  have h6 : (2097152#64 : Word) + signExtend12 48 = 2097200#64 := by decide
  have h7 : (2097152#64 : Word) + signExtend12 56 = 2097208#64 := by decide
  have h8 : (2097152#64 : Word) + signExtend12 64 = 2097216#64 := by decide
  have h9 : (2097152#64 : Word) + signExtend12 72 = 2097224#64 := by decide
  have h10 : (2097152#64 : Word) + signExtend12 80 = 2097232#64 := by decide
  have h11 : (2097152#64 : Word) + signExtend12 88 = 2097240#64 := by decide
  have h12 : (2097152#64 : Word) + signExtend12 96 = 2097248#64 := by decide
  have h13 : (2097152#64 : Word) + signExtend12 104 = 2097256#64 := by decide
  have h14 : (2097152#64 : Word) + signExtend12 112 = 2097264#64 := by decide
  have h15 : (2097152#64 : Word) + signExtend12 120 = 2097272#64 := by decide
  have h16 : (2097152#64 : Word) + signExtend12 128 = 2097280#64 := by decide
  simp only [seg_a4, List.take, List.foldl, evalI, upd, hx10, minor,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    reduceCtorEq, ↓reduceIte, and_self]

private theorem eval_acc_blk (m : Word → Word) (f : Reg → Word) (rp ra rb rc rd : Reg)
    (h1 : rp ≠ .x28 ∧ rp ≠ .x29 ∧ rp ≠ .x7 ∧ rp ≠ .x8)
    (h2 : rc ≠ .x28 ∧ rd ≠ .x28) :
    let blk : List Instr := [
      .MUL .x28 ra rb, .MUL .x29 rc rd, .SUB .x7 .x28 .x29,
      .MUL .x8 rp .x7, .MULH .x9 rp .x7,
      .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13]
    let g := blk.foldl (evalI m) f
    let r := accStep (f .x1) (f .x2) (f rp) (minor (f ra) (f rb) (f rc) (f rd))
    g .x1 = r.1 ∧ g .x2 = r.2 ∧
    (∀ reg, reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x13 → reg ≠ .x1 → reg ≠ .x2 → g reg = f reg) := by
  intro blk g r
  have e1 : g .x1 = r.1 := by
    simp only [g, blk, r, accStep, minor, List.foldl, evalI, upd, reduceCtorEq, ↓reduceIte,
      h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2]
  have e2 : g .x2 = r.2 := by
    simp only [g, blk, r, accStep, minor, List.foldl, evalI, upd, reduceCtorEq, ↓reduceIte,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2]
    rfl
  refine ⟨e1, e2, fun reg h28 h29 h7 h8 h9 h13 hx1 hx2 => ?_⟩
  simp only [g, blk, List.foldl, evalI, upd, reduceCtorEq, ↓reduceIte,
    h28, h29, h7, h8, h9, h13, hx1, hx2]

private theorem eval_blk1 (m : Word → Word) (f0 : Reg → Word) :
    let blk : List Instr := [
      .MUL .x28 .x24 .x31, .MUL .x29 .x25 .x30, .SUB .x7 .x28 .x29,
      .MUL .x1 .x16 .x7, .MULH .x2 .x16 .x7]
    let f1 := blk.foldl (evalI m) f0
    f1 .x1 = f0 .x16 * minor (f0 .x24) (f0 .x31) (f0 .x25) (f0 .x30) ∧
    f1 .x2 = rv64_mulh (f0 .x16) (minor (f0 .x24) (f0 .x31) (f0 .x25) (f0 .x30)) ∧
    (∀ reg, reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x7 → reg ≠ .x1 → reg ≠ .x2 → f1 reg = f0 reg) := by
  intro blk f1
  refine ⟨?_, ?_, fun reg h28 h29 h7 hx1 hx2 => ?_⟩
  · simp only [f1, blk, List.foldl, evalI, upd, minor, reduceCtorEq, ↓reduceIte]
  · simp only [f1, blk, List.foldl, evalI, upd, minor, reduceCtorEq, ↓reduceIte]
  · simp only [f1, blk, List.foldl, evalI, upd, reduceCtorEq, ↓reduceIte, h28, h29, h7, hx1, hx2]

private theorem eval_a4 (m : Word → Word) (f : Reg → Word) (hx10 : f .x10 = 2097152#64) :
    let g := seg_a4.foldl (evalI m) f
    let r := det4Words (m 2097160#64) (m 2097168#64) (m 2097176#64) (m 2097184#64)
                       (m 2097192#64) (m 2097200#64) (m 2097208#64) (m 2097216#64)
                       (m 2097224#64) (m 2097232#64) (m 2097240#64) (m 2097248#64)
                       (m 2097256#64) (m 2097264#64) (m 2097272#64) (m 2097280#64)
    g .x1 = r.1 ∧ g .x2 = r.2 ∧
    g .x6 = m 2097160#64 ∧ g .x12 = m 2097192#64 ∧ g .x22 = m 2097224#64 ∧ g .x26 = m 2097256#64 ∧
    g .x11 = f .x11 ∧ g .x0 = f .x0 := by
  have hsplit : seg_a4 = seg_a4.take 34 ++
      [.MUL .x28 .x24 .x31, .MUL .x29 .x25 .x30, .SUB .x7 .x28 .x29, .MUL .x1 .x16 .x7, .MULH .x2 .x16 .x7] ++
      [.MUL .x28 .x23 .x31, .MUL .x29 .x25 .x27, .SUB .x7 .x28 .x29, .MUL .x8 .x17 .x7, .MULH .x9 .x17 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] ++
      [.MUL .x28 .x23 .x30, .MUL .x29 .x24 .x27, .SUB .x7 .x28 .x29, .MUL .x8 .x18 .x7, .MULH .x9 .x18 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] ++
      [.MUL .x28 .x22 .x31, .MUL .x29 .x25 .x26, .SUB .x7 .x28 .x29, .MUL .x8 .x19 .x7, .MULH .x9 .x19 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] ++
      [.MUL .x28 .x22 .x30, .MUL .x29 .x24 .x26, .SUB .x7 .x28 .x29, .MUL .x8 .x20 .x7, .MULH .x9 .x20 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] ++
      [.MUL .x28 .x22 .x27, .MUL .x29 .x23 .x26, .SUB .x7 .x28 .x29, .MUL .x8 .x21 .x7, .MULH .x9 .x21 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] := by rfl
  dsimp only
  rw [hsplit]
  simp only [List.foldl_append]
  have p0 := eval_a4_part1 m f hx10
  generalize (seg_a4.take 34).foldl (evalI m) f = f0 at p0 ⊢
  obtain ⟨f1_x1, f1_x2, f1_keep⟩ := eval_blk1 m f0
  generalize ([.MUL .x28 .x24 .x31, .MUL .x29 .x25 .x30, .SUB .x7 .x28 .x29,
      .MUL .x1 .x16 .x7, .MULH .x2 .x16 .x7] : List Instr).foldl (evalI m) f0 = f1 at f1_x1 f1_x2 f1_keep ⊢
  obtain ⟨f2_x1, f2_x2, f2_k⟩ := eval_acc_blk m f1 .x17 .x23 .x31 .x25 .x27 (by decide) (by decide)
  generalize ([.MUL .x28 .x23 .x31, .MUL .x29 .x25 .x27, .SUB .x7 .x28 .x29, .MUL .x8 .x17 .x7, .MULH .x9 .x17 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] : List Instr).foldl (evalI m) f1 = f2 at f2_x1 f2_x2 f2_k ⊢
  obtain ⟨f3_x1, f3_x2, f3_k⟩ := eval_acc_blk m f2 .x18 .x23 .x30 .x24 .x27 (by decide) (by decide)
  generalize ([.MUL .x28 .x23 .x30, .MUL .x29 .x24 .x27, .SUB .x7 .x28 .x29, .MUL .x8 .x18 .x7, .MULH .x9 .x18 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] : List Instr).foldl (evalI m) f2 = f3 at f3_x1 f3_x2 f3_k ⊢
  obtain ⟨f4_x1, f4_x2, f4_k⟩ := eval_acc_blk m f3 .x19 .x22 .x31 .x25 .x26 (by decide) (by decide)
  generalize ([.MUL .x28 .x22 .x31, .MUL .x29 .x25 .x26, .SUB .x7 .x28 .x29, .MUL .x8 .x19 .x7, .MULH .x9 .x19 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] : List Instr).foldl (evalI m) f3 = f4 at f4_x1 f4_x2 f4_k ⊢
  obtain ⟨f5_x1, f5_x2, f5_k⟩ := eval_acc_blk m f4 .x20 .x22 .x30 .x24 .x26 (by decide) (by decide)
  generalize ([.MUL .x28 .x22 .x30, .MUL .x29 .x24 .x26, .SUB .x7 .x28 .x29, .MUL .x8 .x20 .x7, .MULH .x9 .x20 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] : List Instr).foldl (evalI m) f4 = f5 at f5_x1 f5_x2 f5_k ⊢
  obtain ⟨f6_x1, f6_x2, f6_k⟩ := eval_acc_blk m f5 .x21 .x22 .x27 .x23 .x26 (by decide) (by decide)
  generalize ([.MUL .x28 .x22 .x27, .MUL .x29 .x23 .x26, .SUB .x7 .x28 .x29, .MUL .x8 .x21 .x7, .MULH .x9 .x21 .x7,
       .ADD .x1 .x1 .x8, .SLTU .x13 .x1 .x8, .ADD .x2 .x2 .x9, .ADD .x2 .x2 .x13] : List Instr).foldl (evalI m) f5 = f6 at f6_x1 f6_x2 f6_k ⊢
  have keep (reg : Reg) (h28 : reg ≠ .x28) (h29 : reg ≠ .x29) (h7 : reg ≠ .x7) (h8 : reg ≠ .x8)
      (h9 : reg ≠ .x9) (h13 : reg ≠ .x13) (hx1 : reg ≠ .x1) (hx2 : reg ≠ .x2) :
      f5 reg = f0 reg ∧ f4 reg = f0 reg ∧ f3 reg = f0 reg ∧ f2 reg = f0 reg ∧ f1 reg = f0 reg := by
    have k1 := f1_keep reg h28 h29 h7 hx1 hx2
    have k2 := (f2_k reg h28 h29 h7 h8 h9 h13 hx1 hx2).trans k1
    have k3 := (f3_k reg h28 h29 h7 h8 h9 h13 hx1 hx2).trans k2
    have k4 := (f4_k reg h28 h29 h7 h8 h9 h13 hx1 hx2).trans k3
    have k5 := (f5_k reg h28 h29 h7 h8 h9 h13 hx1 hx2).trans k4
    exact ⟨k5, k4, k3, k2, k1⟩
  have hreg (reg : Reg) (h28 : reg ≠ .x28) (h29 : reg ≠ .x29) (h7 : reg ≠ .x7) (h8 : reg ≠ .x8)
      (h9 : reg ≠ .x9) (h13 : reg ≠ .x13) (hx1 : reg ≠ .x1) (hx2 : reg ≠ .x2) :=
    (f6_k reg h28 h29 h7 h8 h9 h13 hx1 hx2).trans (keep reg h28 h29 h7 h8 h9 h13 hx1 hx2).1
  have h17_1 := (keep .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
  have h18_2 := (keep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  have h19_3 := (keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  have h20_4 := (keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  have h21_5 := (keep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have h22_3 := (keep .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  have h22_4 := (keep .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  have h22_5 := (keep .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have h23_1 := (keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
  have h23_2 := (keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  have h23_5 := (keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have h24_2 := (keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  have h24_4 := (keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  have h25_1 := (keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
  have h25_3 := (keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  have h26_3 := (keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  have h26_4 := (keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  have h26_5 := (keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have h27_1 := (keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
  have h27_2 := (keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  have h27_5 := (keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have h30_2 := (keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1
  have h30_4 := (keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.1
  have h31_1 := (keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2
  have h31_3 := (keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1
  obtain ⟨e6, e12, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e30, e31, e11, e0⟩ := p0
  set a00 := m 2097160#64; set a01 := m 2097168#64; set a02 := m 2097176#64; set a03 := m 2097184#64
  set a10 := m 2097192#64; set a11 := m 2097200#64; set a12 := m 2097208#64; set a13 := m 2097216#64
  set a20 := m 2097224#64; set a21 := m 2097232#64; set a22 := m 2097240#64; set a23 := m 2097248#64
  set a30 := m 2097256#64; set a31 := m 2097264#64; set a32 := m 2097272#64; set a33 := m 2097280#64
  set p01 := minor a00 a11 a01 a10; set p02 := minor a02 a10 a00 a12; set p03 := minor a00 a13 a03 a10
  set p12 := minor a01 a12 a02 a11; set p13 := minor a03 a11 a01 a13; set p23 := minor a02 a13 a03 a12
  set q23 := minor a22 a33 a23 a32; set q13 := minor a21 a33 a23 a31; set q12 := minor a21 a32 a22 a31
  set q03 := minor a20 a33 a23 a30; set q02 := minor a20 a32 a22 a30; set q01 := minor a20 a31 a21 a30
  set t2 := accStep (p01 * q23) (rv64_mulh p01 q23) p02 q13
  set t3 := accStep t2.1 t2.2 p03 q12
  set t4 := accStep t3.1 t3.2 p12 q03
  set t5 := accStep t4.1 t4.2 p13 q02
  set t6 := accStep t5.1 t5.2 p23 q01
  have ht1 : f1 .x1 = p01 * q23 ∧ f1 .x2 = rv64_mulh p01 q23 := by
    rw [f1_x1, f1_x2, e16, e24, e31, e25, e30]; exact ⟨rfl, rfl⟩
  have ht2 : f2 .x1 = t2.1 ∧ f2 .x2 = t2.2 := by
    rw [f2_x1, f2_x2, ht1.1, ht1.2, h17_1, h23_1, h31_1, h25_1, h27_1, e17, e23, e31, e25, e27]; exact ⟨rfl, rfl⟩
  have ht3 : f3 .x1 = t3.1 ∧ f3 .x2 = t3.2 := by
    rw [f3_x1, f3_x2, ht2.1, ht2.2, h18_2, h23_2, h30_2, h24_2, h27_2, e18, e23, e30, e24, e27]; exact ⟨rfl, rfl⟩
  have ht4 : f4 .x1 = t4.1 ∧ f4 .x2 = t4.2 := by
    rw [f4_x1, f4_x2, ht3.1, ht3.2, h19_3, h22_3, h31_3, h25_3, h26_3, e19, e22, e31, e25, e26]; exact ⟨rfl, rfl⟩
  have ht5 : f5 .x1 = t5.1 ∧ f5 .x2 = t5.2 := by
    rw [f5_x1, f5_x2, ht4.1, ht4.2, h20_4, h22_4, h30_4, h24_4, h26_4, e20, e22, e30, e24, e26]; exact ⟨rfl, rfl⟩
  have ht6 : f6 .x1 = t6.1 ∧ f6 .x2 = t6.2 := by
    rw [f6_x1, f6_x2, ht5.1, ht5.2, h21_5, h22_5, h27_5, h23_5, h26_5, e21, e22, e27, e23, e26]; exact ⟨rfl, rfl⟩
  refine ⟨ht6.1, ht6.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e6]
  · rw [hreg .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e12]
  · rw [hreg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e22]
  · rw [hreg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e26]
  · rw [hreg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e11]
  · rw [hreg .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e0]

private theorem eval_b4 (m : Word → Word) (f : Reg → Word) (hx0 : f .x0 = 0#64) :
    let g := seg_b4.foldl (evalI m) f
    g .x5 = 1#64 ∧ g .x10 = 0#64 ∧ g .x0 = 0#64 ∧
    g .x1 = f .x1 ∧ g .x2 = f .x2 ∧ g .x7 = BitVec.sshiftRight (f .x1) 63 ∧
    g .x6 = f .x6 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 ∧ g .x22 = f .x22 ∧ g .x26 = f .x26 := by
  simp [seg_b4, evalI, upd, hx0, signExtend12]

private theorem eval_c4 (m : Word → Word) (f : Reg → Word) :
    let g := seg_c4.foldl (evalI m) f
    g .x5 = f .x5 ∧ g .x10 = f .x10 ∧ g .x0 = f .x0 ∧
    g .x1 = f .x1 ∧ g .x6 = f .x6 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 ∧
    g .x22 = f .x22 ∧ g .x26 = f .x26 ∧
    g .x7 = (if BitVec.ult (BitVec.sshiftRight (f .x1) 18 + 1#64) 2#64 then 1#64 else 0#64) := by
  simp [seg_c4, evalI, upd, signExtend12]

/-! ### Shared DET exit block (instructions 157..158) -/

private theorem halts_det {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hk : 0 < k) (hk4 : k ≤ 4)
    (u : State) (hpc : u.pc = BitVec.ofNat 64 (4096 + 4 * 157))
    (h5 : u.getReg .x5 = 1#64) (h10 : u.getReg .x10 = 0#64)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + k * k)))
    (hblank : ∀ i : Fin k, i.val ≠ 0 →
      u.getMem (BitVec.ofNat 64 (2097152 + 8 * (1 + k * k) + 8 * i.val)) = 0#64) :
    ∃ fin, HaltsAt (dimensionRegions p k image 8544 11586 1) image u 1 1 fin ∧
      riscvDimensionOutput p k 11586 1 fin = cramerVec hk (u.getReg .x1).toInt := by
  let r := dimensionRegions p k image 8544 11586 1
  have hu0 : usable r image (u.getReg .x11 + signExtend12 0) true := by
    rw [h11, show signExtend12 0 = BitVec.ofNat 64 (8 * 0) by decide]
    exact usable_out hp1 hp4 hk4 0 hk
  let fin := execInstrBr u (.SD .x11 .x1 0)
  have r0 := sd_run (r := r) (image := image) hpc (by decide) fd_sdD hu0
  obtain ⟨fpc, fregs, fmem⟩ := sd_state u .x1 0
  have fpc' : fin.pc = BitVec.ofNat 64 (4096 + 4 * 158) := by rw [fpc, hpc, pc_succ]
  have halt := HaltsAt.of_run r0 (HaltsAt.ecall (fetch_ok fpc' (by decide) fd_ecallD)
    ((fregs .x5).trans h5) ((fregs .x10).trans h10))
  refine ⟨fin, halt, ?_⟩
  funext i
  unfold riscvDimensionOutput
  rw [outputLimbs_one hp1 hp4, outBase_eq hp1 hp4]
  simp only [decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [fmem, h11, show signExtend12 0 = 0#64 by decide, BitVec.add_zero]
  by_cases hi : i = ⟨0, hk⟩
  · subst hi
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, ↓reduceIte, cramerVec]
  · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hkk : k * k ≤ 16 := Nat.mul_le_mul hk4 hk4
    have hane : BitVec.ofNat 64 (2097152 + 8 * (1 + k * k) + 8 * i.val) ≠
        BitVec.ofNat 64 (2097152 + 8 * (1 + k * k)) := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2097152 + 8 * (1 + k * k) + 8 * i.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2097152 + 8 * (1 + k * k) < 2 ^ 64)] at this
      omega
    rw [if_neg hane, hblank i hne]
    simp [cramerVec, hi]

/-! ### Dimension-specific runners -/

private theorem det2_eq (B : Basis 2) :
    B.det = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
  rw [Matrix.det_fin_two]

private theorem det3_eq (B : Basis 3) :
    B.det = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) +
            B 0 1 * (B 1 2 * B 2 0 - B 1 0 * B 2 2) +
            B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
  rw [Matrix.det_fin_three]; ring

private theorem det3_bound (B : Basis 3) (hB : ∀ i j, |B i j| ≤ 131071) :
    |B.det| ≤ 2 ^ 62 := by
  have m (i j k l m n o p : Fin 3) : |B i j * B k l - B m n * B o p| ≤ 2 ^ 36 :=
    minor_bound _ _ _ _ (hB i j) (hB k l) (hB m n) (hB o p)
  have p3 (a b : ℤ) (ha : |a| ≤ 131071) (hb : |b| ≤ 2 ^ 36) : |a * b| ≤ 131071 * 2 ^ 36 := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  rw [det3_eq]
  have t1 := p3 _ _ (hB 0 0) (m 1 1 2 2 1 2 2 1)
  have t2 := p3 _ _ (hB 0 1) (m 1 2 2 0 1 0 2 2)
  have t3 := p3 _ _ (hB 0 2) (m 1 0 2 1 1 1 2 0)
  have h1 := abs_add_le (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) + B 0 1 * (B 1 2 * B 2 0 - B 1 0 * B 2 2))
    (B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0))
  have h2 := abs_add_le (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1))
    (B 0 1 * (B 1 2 * B 2 0 - B 1 0 * B 2 2))
  linarith

private theorem det3Word_ofInt (B : Basis 3) :
    det3Word (BitVec.ofInt 64 (B 0 0)) (BitVec.ofInt 64 (B 0 1)) (BitVec.ofInt 64 (B 0 2))
             (BitVec.ofInt 64 (B 1 0)) (BitVec.ofInt 64 (B 1 1)) (BitVec.ofInt 64 (B 1 2))
             (BitVec.ofInt 64 (B 2 0)) (BitVec.ofInt 64 (B 2 1)) (BitVec.ofInt 64 (B 2 2)) =
      BitVec.ofInt 64 B.det := by
  unfold det3Word
  simp only [minor_ofInt, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  rw [det3_eq]

private theorem det2_bound (B : Basis 2) (hB : ∀ i j, |B i j| ≤ 131071) :
    |B.det| ≤ 2 ^ 62 := by
  rw [det2_eq]
  have := minor_bound _ _ _ _ (hB 0 0) (hB 1 1) (hB 0 1) (hB 1 0)
  have : (2 : ℤ) ^ 36 ≤ 2 ^ 62 := by norm_num
  linarith

private theorem usable_in_off {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hk : k ≤ 4)
    (off : BitVec 12) (idx : Nat) (hidx1 : 1 ≤ idx) (hidx2 : idx ≤ k * k)
    (heq : (2097152#64 : Word) + signExtend12 off = BitVec.ofNat 64 (2097152 + 8 * idx)) :
    usable (dimensionRegions p k image 8544 11586 1) image ((2097152#64 : Word) + signExtend12 off) false := by
  rw [heq]
  exact usable_in hp1 hp4 hk idx hidx1 hidx2

private theorem blank_init {p k : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hk4 : k ≤ 4) (B : Basis k)
    (i : Fin k) :
    (riscvDimensionInitial p image B 8544 11586 1).getMem
      (BitVec.ofNat 64 (2097152 + 8 * (1 + k * k) + 8 * i.val)) = 0#64 := by
  apply init_blank image B 8544 11586 1 rfl
  have hkk : k * k ≤ 16 := Nat.mul_le_mul hk4 hk4
  rw [outBase_eq hp1 hp4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2097152 + 8 * (1 + k * k) + 8 * i.val < 2 ^ 64)]
  omega

private theorem dispatch_step {p k : Nat} (hk4 : k ≤ 4) (B : Basis k) :
    let r := dimensionRegions p k image 8544 11586 1
    let s := riscvDimensionInitial p image B 8544 11586 1
    ∃ t, GuardedRuns r image s t 2 2 ∧
      t.pc = (if k = 4 then BitVec.ofNat 64 (4096 + 4 * 2) else BitVec.ofNat 64 (4096 + 4 * 99)) ∧
      t.getReg .x10 = 2097152#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getReg .x12 = BitVec.ofNat 64 k ∧
      t.getReg .x0 = 0#64 ∧
      t.getMem = s.getMem := by
  intro r s
  have hpc0 : s.pc = BitVec.ofNat 64 (4096 + 4 * 0) := init_pc image B 8544 11586 1
  obtain ⟨r0, pc1, reg1, mem1⟩ := seg_B r image seg_d0 0 s sha_d0 dec_d0 (by decide) hpc0
  rw [len_d0, cyc_d0] at r0
  rw [len_d0] at pc1
  let s1 := seg_d0.foldl execInstrBr s
  have ev0 := eval_d0 s.getMem s.getReg
  have hsx0 : s.getReg .x0 = 0#64 := rfl
  have hs1x5 : s1.getReg .x5 = 4#64 := by rw [congrFun reg1 .x5, ev0.1, hsx0]; decide
  have hs1x12 : s1.getReg .x12 = BitVec.ofNat 64 k := by rw [congrFun reg1 .x12, ev0.2.2.2, init_x12]
  let t := execInstrBr s1 (.BNE .x12 .x5 392)
  have r1 := bne_run (r := r) (image := image) pc1 (by decide) fd_bne_dispatch rfl
  obtain ⟨tpc, tregs, tmem⟩ := bne_state s1 .x12 .x5 392
  refine ⟨t, r0.thenDo r1, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [tpc, hs1x12, hs1x5, pc1]
    by_cases h4 : k = 4
    · subst h4
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      decide
    · have hne : BitVec.ofNat 64 k ≠ 4#64 := by
        intro eq
        have := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at this
        omega
      rw [if_pos hne, if_neg h4]; decide
  · rw [tregs .x10, congrFun reg1 .x10, ev0.2.1, init_x10]; rfl
  · rw [tregs .x11, congrFun reg1 .x11, ev0.2.2.1, init_x11]
  · rw [tregs .x12, hs1x12]
  · funext a; rw [tmem a, congrFun mem1 a]

/-! ### Column exit blocks -/

private theorem halts_col4 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (B : Basis 4)
    (hB : ∀ i j, |B i j| ≤ 131071) (u : State)
    (hpc : u.pc = BitVec.ofNat 64 (4096 + 4 * 94))
    (h5 : u.getReg .x5 = 1#64) (h10 : u.getReg .x10 = 0#64)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 4 * 4)))
    (h6 : u.getReg .x6 = BitVec.ofInt 64 (B 0 0))
    (h12 : u.getReg .x12 = BitVec.ofInt 64 (B 1 0))
    (h22 : u.getReg .x22 = BitVec.ofInt 64 (B 2 0))
    (h26 : u.getReg .x26 = BitVec.ofInt 64 (B 3 0)) :
    ∃ fin, HaltsAt (dimensionRegions p 4 image 8544 11586 1) image u 4 4 fin ∧
      riscvDimensionOutput p 4 11586 1 fin = colVec (by omega) B := by
  let r := dimensionRegions p 4 image 8544 11586 1
  have hu0 : usable r image (u.getReg .x11 + signExtend12 0) true := by
    rw [h11, show signExtend12 0 = BitVec.ofNat 64 (8 * 0) by decide]
    exact usable_out hp1 hp4 (by omega) 0 (by omega)
  let u1 := execInstrBr u (.SD .x11 .x6 0)
  have r0 := sd_run (r := r) (image := image) hpc (by decide) fd_sd4_0 hu0
  obtain ⟨pc1, reg1, mem1⟩ := sd_state u .x6 0
  have pc1' : u1.pc = BitVec.ofNat 64 (4096 + 4 * 95) := by rw [pc1, hpc, pc_succ]
  have hu1 : usable r image (u1.getReg .x11 + signExtend12 8) true := by
    rw [reg1 .x11, h11, show signExtend12 8 = BitVec.ofNat 64 (8 * 1) by decide]
    exact usable_out hp1 hp4 (by omega) 1 (by omega)
  let u2 := execInstrBr u1 (.SD .x11 .x12 8)
  have r1 := sd_run (r := r) (image := image) pc1' (by decide) fd_sd4_1 hu1
  obtain ⟨pc2, reg2, mem2⟩ := sd_state u1 .x12 8
  have pc2' : u2.pc = BitVec.ofNat 64 (4096 + 4 * 96) := by rw [pc2, pc1', pc_succ]
  have hu2 : usable r image (u2.getReg .x11 + signExtend12 16) true := by
    rw [reg2 .x11, reg1 .x11, h11, show signExtend12 16 = BitVec.ofNat 64 (8 * 2) by decide]
    exact usable_out hp1 hp4 (by omega) 2 (by omega)
  let u3 := execInstrBr u2 (.SD .x11 .x22 16)
  have r2 := sd_run (r := r) (image := image) pc2' (by decide) fd_sd4_2 hu2
  obtain ⟨pc3, reg3, mem3⟩ := sd_state u2 .x22 16
  have pc3' : u3.pc = BitVec.ofNat 64 (4096 + 4 * 97) := by rw [pc3, pc2', pc_succ]
  have hu3 : usable r image (u3.getReg .x11 + signExtend12 24) true := by
    rw [reg3 .x11, reg2 .x11, reg1 .x11, h11, show signExtend12 24 = BitVec.ofNat 64 (8 * 3) by decide]
    exact usable_out hp1 hp4 (by omega) 3 (by omega)
  let u4 := execInstrBr u3 (.SD .x11 .x26 24)
  have r3 := sd_run (r := r) (image := image) pc3' (by decide) fd_sd4_3 hu3
  obtain ⟨pc4, reg4, mem4⟩ := sd_state u3 .x26 24
  have pc4' : u4.pc = BitVec.ofNat 64 (4096 + 4 * 98) := by rw [pc4, pc3', pc_succ]
  have halt := HaltsAt.of_run (((r0.thenDo r1).thenDo r2).thenDo r3)
    (HaltsAt.ecall (fetch_ok pc4' (by decide) fd_ecall4)
      (by rw [reg4 .x5, reg3 .x5, reg2 .x5, reg1 .x5, h5]; rfl)
      (by rw [reg4 .x10, reg3 .x10, reg2 .x10, reg1 .x10, h10]; rfl))
  refine ⟨u4, halt, ?_⟩
  funext i
  unfold riscvDimensionOutput colVec
  rw [outputLimbs_one hp1 hp4, outBase_eq hp1 hp4]
  simp only [decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [mem4, mem3, mem2, mem1, reg3 .x11, reg2 .x11, reg1 .x11,
      reg3 .x26, reg2 .x26, reg1 .x26, reg2 .x22, reg1 .x22, reg1 .x12,
      h11, h6, h12, h22, h26]
  fin_cases i
  · dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact toInt_ofInt_small (B 0 0) (by have := hB 0 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  · dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact toInt_ofInt_small (B 1 0) (by have := hB 1 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  · dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact toInt_ofInt_small (B 2 0) (by have := hB 2 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  · dsimp only
    rw [if_pos (by decide)]
    exact toInt_ofInt_small (B 3 0) (by have := hB 3 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])

private theorem halts_col3 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (B : Basis 3)
    (hB : ∀ i j, |B i j| ≤ 131071) (u : State)
    (hpc : u.pc = BitVec.ofNat 64 (4096 + 4 * 153))
    (h5 : u.getReg .x5 = 1#64) (h10 : u.getReg .x10 = 0#64)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 3 * 3)))
    (h6 : u.getReg .x6 = BitVec.ofInt 64 (B 0 0))
    (h12 : u.getReg .x12 = BitVec.ofInt 64 (B 1 0))
    (h15 : u.getReg .x15 = BitVec.ofInt 64 (B 2 0)) :
    ∃ fin, HaltsAt (dimensionRegions p 3 image 8544 11586 1) image u 3 3 fin ∧
      riscvDimensionOutput p 3 11586 1 fin = colVec (by omega) B := by
  let r := dimensionRegions p 3 image 8544 11586 1
  have hu0 : usable r image (u.getReg .x11 + signExtend12 0) true := by
    rw [h11, show signExtend12 0 = BitVec.ofNat 64 (8 * 0) by decide]
    exact usable_out hp1 hp4 (by omega) 0 (by omega)
  let u1 := execInstrBr u (.SD .x11 .x6 0)
  have r0 := sd_run (r := r) (image := image) hpc (by decide) fd_sd3_0 hu0
  obtain ⟨pc1, reg1, mem1⟩ := sd_state u .x6 0
  have pc1' : u1.pc = BitVec.ofNat 64 (4096 + 4 * 154) := by rw [pc1, hpc, pc_succ]
  have hu1 : usable r image (u1.getReg .x11 + signExtend12 8) true := by
    rw [reg1 .x11, h11, show signExtend12 8 = BitVec.ofNat 64 (8 * 1) by decide]
    exact usable_out hp1 hp4 (by omega) 1 (by omega)
  let u2 := execInstrBr u1 (.SD .x11 .x12 8)
  have r1 := sd_run (r := r) (image := image) pc1' (by decide) fd_sd3_1 hu1
  obtain ⟨pc2, reg2, mem2⟩ := sd_state u1 .x12 8
  have pc2' : u2.pc = BitVec.ofNat 64 (4096 + 4 * 155) := by rw [pc2, pc1', pc_succ]
  have hu2 : usable r image (u2.getReg .x11 + signExtend12 16) true := by
    rw [reg2 .x11, reg1 .x11, h11, show signExtend12 16 = BitVec.ofNat 64 (8 * 2) by decide]
    exact usable_out hp1 hp4 (by omega) 2 (by omega)
  let u3 := execInstrBr u2 (.SD .x11 .x15 16)
  have r2 := sd_run (r := r) (image := image) pc2' (by decide) fd_sd3_2 hu2
  obtain ⟨pc3, reg3, mem3⟩ := sd_state u2 .x15 16
  have pc3' : u3.pc = BitVec.ofNat 64 (4096 + 4 * 156) := by rw [pc3, pc2', pc_succ]
  have halt := HaltsAt.of_run ((r0.thenDo r1).thenDo r2)
    (HaltsAt.ecall (fetch_ok pc3' (by decide) fd_ecall3)
      (by rw [reg3 .x5, reg2 .x5, reg1 .x5, h5]; rfl)
      (by rw [reg3 .x10, reg2 .x10, reg1 .x10, h10]; rfl))
  refine ⟨u3, halt, ?_⟩
  funext i
  unfold riscvDimensionOutput colVec
  rw [outputLimbs_one hp1 hp4, outBase_eq hp1 hp4]
  simp only [decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [mem3, mem2, mem1, reg2 .x11, reg1 .x11, reg2 .x15, reg1 .x15, reg1 .x12, h11, h6, h12, h15]
  fin_cases i
  · dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact toInt_ofInt_small (B 0 0) (by have := hB 0 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  · dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact toInt_ofInt_small (B 1 0) (by have := hB 1 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  · dsimp only
    rw [if_pos (by decide)]
    exact toInt_ofInt_small (B 2 0) (by have := hB 2 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])

private theorem halts_col2 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (B : Basis 2)
    (hB : ∀ i j, |B i j| ≤ 131071) (u : State)
    (hpc : u.pc = BitVec.ofNat 64 (4096 + 4 * 121))
    (h5 : u.getReg .x5 = 1#64) (h10 : u.getReg .x10 = 0#64)
    (h11 : u.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 2 * 2)))
    (h6 : u.getReg .x6 = BitVec.ofInt 64 (B 0 0))
    (h12 : u.getReg .x12 = BitVec.ofInt 64 (B 1 0)) :
    ∃ fin, HaltsAt (dimensionRegions p 2 image 8544 11586 1) image u 2 2 fin ∧
      riscvDimensionOutput p 2 11586 1 fin = colVec (by omega) B := by
  let r := dimensionRegions p 2 image 8544 11586 1
  have hu0 : usable r image (u.getReg .x11 + signExtend12 0) true := by
    rw [h11, show signExtend12 0 = BitVec.ofNat 64 (8 * 0) by decide]
    exact usable_out hp1 hp4 (by omega) 0 (by omega)
  let u1 := execInstrBr u (.SD .x11 .x6 0)
  have r0 := sd_run (r := r) (image := image) hpc (by decide) fd_sd2_0 hu0
  obtain ⟨pc1, reg1, mem1⟩ := sd_state u .x6 0
  have pc1' : u1.pc = BitVec.ofNat 64 (4096 + 4 * 122) := by rw [pc1, hpc, pc_succ]
  have hu1 : usable r image (u1.getReg .x11 + signExtend12 8) true := by
    rw [reg1 .x11, h11, show signExtend12 8 = BitVec.ofNat 64 (8 * 1) by decide]
    exact usable_out hp1 hp4 (by omega) 1 (by omega)
  let u2 := execInstrBr u1 (.SD .x11 .x12 8)
  have r1 := sd_run (r := r) (image := image) pc1' (by decide) fd_sd2_1 hu1
  obtain ⟨pc2, reg2, mem2⟩ := sd_state u1 .x12 8
  have pc2' : u2.pc = BitVec.ofNat 64 (4096 + 4 * 123) := by rw [pc2, pc1', pc_succ]
  have halt := HaltsAt.of_run (r0.thenDo r1)
    (HaltsAt.ecall (fetch_ok pc2' (by decide) fd_ecall2)
      (by rw [reg2 .x5, reg1 .x5, h5]; rfl)
      (by rw [reg2 .x10, reg1 .x10, h10]; rfl))
  refine ⟨u2, halt, ?_⟩
  funext i
  unfold riscvDimensionOutput colVec
  rw [outputLimbs_one hp1 hp4, outBase_eq hp1 hp4]
  simp only [decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [mem2, mem1, reg1 .x11, reg1 .x12, h11, h6, h12]
  fin_cases i
  · dsimp only
    rw [if_neg (by decide), if_pos (by decide)]
    exact toInt_ofInt_small (B 0 0) (by have := hB 0 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  · dsimp only
    rw [if_pos (by decide)]
    exact toInt_ofInt_small (B 1 0) (by have := hB 1 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])

/-! ### Runners for k = 4, 3, 2, 1 -/

private theorem run_k4 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hkp : 4 ≤ p) (B : Basis 4)
    (input : RiscvDimensionInput p B) :
    let res := execute image 135 (riscvDimensionInitial p image B 8544 11586 1)
      (some (dimensionRegions p 4 image 8544 11586 1))
    res.exit = .success ∧
      HermiteShortVector 11586 1 B (riscvDimensionOutput p 4 11586 1 res.state) ∧
      res.cycles ≤ 135 := by
  let r := dimensionRegions p 4 image 8544 11586 1
  let s := riscvDimensionInitial p image B 8544 11586 1
  have hB : ∀ i j, |B i j| ≤ 131071 := entry_bound_of_pos hp1 hp4 B input
  have hil : inputLimbs p = 1 := inputLimbs_one hp1 hp4
  have hmem (i j : Fin 4) (addr : Word)
      (ha : addr = BitVec.ofNat 64 (2097152 + 8 * (4 * i.val + j.val + 1))) :
      s.getMem addr = BitVec.ofInt 64 (B i j) := init_word image B 8544 11586 1 hp4 hkp hil i j addr ha
  obtain ⟨t0, g0, pc0, x10_0, x11_0, _, _, mem0⟩ := dispatch_step (p := p) (by omega) B
  simp only [↓reduceIte] at pc0
  rw [outBase_eq hp1 hp4] at x11_0
  have hld4 : ∀ off ∈ loadOffsets seg_a4, usable r image ((2097152#64 : Word) + signExtend12 off) false := by
    intro off hoff
    simp only [seg_a4, loadOffsets, List.filterMap, List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact usable_in_off hp1 hp4 (by omega) 8 1 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 16 2 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 24 3 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 32 4 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 40 5 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 48 6 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 56 7 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 64 8 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 72 9 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 80 10 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 88 11 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 96 12 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 104 13 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 112 14 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 120 15 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 128 16 (by omega) (by omega) (by decide)
  obtain ⟨ga4, pc1, reg1, mem1⟩ := seg_A r image 2097152#64 seg_a4 2 t0 sha_a4 hld4 dec_a4 (by decide) pc0 x10_0
  rw [len_a4, cyc_a4] at ga4; rw [len_a4] at pc1
  let t1 := seg_a4.foldl execInstrBr t0
  have eva4 := eval_a4 t0.getMem t0.getReg x10_0
  have hdet_eq : det4Words (t0.getMem 2097160#64) (t0.getMem 2097168#64) (t0.getMem 2097176#64) (t0.getMem 2097184#64)
      (t0.getMem 2097192#64) (t0.getMem 2097200#64) (t0.getMem 2097208#64) (t0.getMem 2097216#64)
      (t0.getMem 2097224#64) (t0.getMem 2097232#64) (t0.getMem 2097240#64) (t0.getMem 2097248#64)
      (t0.getMem 2097256#64) (t0.getMem 2097264#64) (t0.getMem 2097272#64) (t0.getMem 2097280#64) =
      det4Words (BitVec.ofInt 64 (B 0 0)) (BitVec.ofInt 64 (B 0 1)) (BitVec.ofInt 64 (B 0 2)) (BitVec.ofInt 64 (B 0 3))
        (BitVec.ofInt 64 (B 1 0)) (BitVec.ofInt 64 (B 1 1)) (BitVec.ofInt 64 (B 1 2)) (BitVec.ofInt 64 (B 1 3))
        (BitVec.ofInt 64 (B 2 0)) (BitVec.ofInt 64 (B 2 1)) (BitVec.ofInt 64 (B 2 2)) (BitVec.ofInt 64 (B 2 3))
        (BitVec.ofInt 64 (B 3 0)) (BitVec.ofInt 64 (B 3 1)) (BitVec.ofInt 64 (B 3 2)) (BitVec.ofInt 64 (B 3 3)) := by
    rw [mem0,
      hmem 0 0 _ (by decide), hmem 0 1 _ (by decide), hmem 0 2 _ (by decide), hmem 0 3 _ (by decide),
      hmem 1 0 _ (by decide), hmem 1 1 _ (by decide), hmem 1 2 _ (by decide), hmem 1 3 _ (by decide),
      hmem 2 0 _ (by decide), hmem 2 1 _ (by decide), hmem 2 2 _ (by decide), hmem 2 3 _ (by decide),
      hmem 3 0 _ (by decide), hmem 3 1 _ (by decide), hmem 3 2 _ (by decide), hmem 3 3 _ (by decide)]
  set d4 := det4Words (BitVec.ofInt 64 (B 0 0)) (BitVec.ofInt 64 (B 0 1)) (BitVec.ofInt 64 (B 0 2)) (BitVec.ofInt 64 (B 0 3))
    (BitVec.ofInt 64 (B 1 0)) (BitVec.ofInt 64 (B 1 1)) (BitVec.ofInt 64 (B 1 2)) (BitVec.ofInt 64 (B 1 3))
    (BitVec.ofInt 64 (B 2 0)) (BitVec.ofInt 64 (B 2 1)) (BitVec.ofInt 64 (B 2 2)) (BitVec.ofInt 64 (B 2 3))
    (BitVec.ofInt 64 (B 3 0)) (BitVec.ofInt 64 (B 3 1)) (BitVec.ofInt 64 (B 3 2)) (BitVec.ofInt 64 (B 3 3))
  have hval : val128 d4.1 d4.2 = B.det := by
    rw [det4_expand B]; exact det4Words_rep B hB
  have t1x1 : t1.getReg .x1 = d4.1 := by rw [congrFun reg1 .x1, eva4.1, hdet_eq]
  have t1x2 : t1.getReg .x2 = d4.2 := by rw [congrFun reg1 .x2, eva4.2.1, hdet_eq]
  have t1x6 : t1.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by
    rw [congrFun reg1 .x6, eva4.2.2.1, mem0, hmem 0 0 _ (by decide)]
  have t1x12 : t1.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by
    rw [congrFun reg1 .x12, eva4.2.2.2.1, mem0, hmem 1 0 _ (by decide)]
  have t1x22 : t1.getReg .x22 = BitVec.ofInt 64 (B 2 0) := by
    rw [congrFun reg1 .x22, eva4.2.2.2.2.1, mem0, hmem 2 0 _ (by decide)]
  have t1x26 : t1.getReg .x26 = BitVec.ofInt 64 (B 3 0) := by
    rw [congrFun reg1 .x26, eva4.2.2.2.2.2.1, mem0, hmem 3 0 _ (by decide)]
  have t1x11 : t1.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 4 * 4)) := by
    rw [congrFun reg1 .x11, eva4.2.2.2.2.2.2.1, x11_0]
  have t1x0 : t1.getReg .x0 = 0#64 := rfl
  obtain ⟨gb4, pc2, reg2, mem2⟩ := seg_B r image seg_b4 86 t1 sha_b4 dec_b4 (by decide) pc1
  rw [len_b4, cyc_b4] at gb4; rw [len_b4] at pc2
  let t2 := seg_b4.foldl execInstrBr t1
  have evb4 := eval_b4 t1.getMem t1.getReg t1x0
  have t2x5 : t2.getReg .x5 = 1#64 := by rw [congrFun reg2 .x5, evb4.1]
  have t2x10 : t2.getReg .x10 = 0#64 := by rw [congrFun reg2 .x10, evb4.2.1]
  have t2x0 : t2.getReg .x0 = 0#64 := rfl
  have t2x1 : t2.getReg .x1 = d4.1 := by rw [congrFun reg2 .x1, evb4.2.2.2.1, t1x1]
  have t2x2 : t2.getReg .x2 = d4.2 := by rw [congrFun reg2 .x2, evb4.2.2.2.2.1, t1x2]
  have t2x7 : t2.getReg .x7 = BitVec.sshiftRight d4.1 63 := by rw [congrFun reg2 .x7, evb4.2.2.2.2.2.1, t1x1]
  have t2x6 : t2.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by rw [congrFun reg2 .x6, evb4.2.2.2.2.2.2.1, t1x6]
  have t2x11 : t2.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 4 * 4)) := by
    rw [congrFun reg2 .x11, evb4.2.2.2.2.2.2.2.1, t1x11]
  have t2x12 : t2.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by rw [congrFun reg2 .x12, evb4.2.2.2.2.2.2.2.2.1, t1x12]
  have t2x22 : t2.getReg .x22 = BitVec.ofInt 64 (B 2 0) := by rw [congrFun reg2 .x22, evb4.2.2.2.2.2.2.2.2.2.1, t1x22]
  have t2x26 : t2.getReg .x26 = BitVec.ofInt 64 (B 3 0) := by rw [congrFun reg2 .x26, evb4.2.2.2.2.2.2.2.2.2.2, t1x26]
  let t3 := execInstrBr t2 (.BNE .x7 .x2 20)
  have gbne1 := bne_run (r := r) (image := image) pc2 (by decide) fd_bne_hi rfl
  obtain ⟨pc3, reg3, mem3⟩ := bne_state t2 .x7 .x2 20
  have gpre := ((g0.thenDo ga4).thenDo gb4).thenDo gbne1
  have hex := exact_test d4.1 d4.2 B.det hval
  by_cases hhi : BitVec.sshiftRight d4.1 63 = d4.2
  · have hdet_int : B.det = d4.1.toInt := hex.1 hhi
    have pc3' : t3.pc = BitVec.ofNat 64 (4096 + 4 * 90) := by
      rw [pc3, t2x7, t2x2, if_neg (not_not.mpr hhi), pc2]; decide
    obtain ⟨gc4, pc4, reg4, mem4⟩ := seg_B r image seg_c4 90 t3 sha_c4 dec_c4 (by decide) pc3'
    rw [len_c4, cyc_c4] at gc4; rw [len_c4] at pc4
    let t4 := seg_c4.foldl execInstrBr t3
    have evc4 := eval_c4 t3.getMem t3.getReg
    have t4x5 : t4.getReg .x5 = 1#64 := by rw [congrFun reg4 .x5, evc4.1, reg3 .x5, t2x5]
    have t4x10 : t4.getReg .x10 = 0#64 := by rw [congrFun reg4 .x10, evc4.2.1, reg3 .x10, t2x10]
    have t4x0 : t4.getReg .x0 = 0#64 := rfl
    have t4x1 : t4.getReg .x1 = d4.1 := by rw [congrFun reg4 .x1, evc4.2.2.2.1, reg3 .x1, t2x1]
    have t4x6 : t4.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by rw [congrFun reg4 .x6, evc4.2.2.2.2.1, reg3 .x6, t2x6]
    have t4x11 : t4.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 4 * 4)) := by
      rw [congrFun reg4 .x11, evc4.2.2.2.2.2.1, reg3 .x11, t2x11]
    have t4x12 : t4.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by rw [congrFun reg4 .x12, evc4.2.2.2.2.2.2.1, reg3 .x12, t2x12]
    have t4x22 : t4.getReg .x22 = BitVec.ofInt 64 (B 2 0) := by rw [congrFun reg4 .x22, evc4.2.2.2.2.2.2.2.1, reg3 .x22, t2x22]
    have t4x26 : t4.getReg .x26 = BitVec.ofInt 64 (B 3 0) := by rw [congrFun reg4 .x26, evc4.2.2.2.2.2.2.2.2.1, reg3 .x26, t2x26]
    have t4x7 : t4.getReg .x7 = (if BitVec.ult (BitVec.sshiftRight d4.1 18 + 1#64) 2#64 then 1#64 else 0#64) := by
      rw [congrFun reg4 .x7, evc4.2.2.2.2.2.2.2.2.2, reg3 .x1, t2x1]
    let t5 := execInstrBr t4 (.BNE .x7 .x0 256)
    have gbne2 := bne_run (r := r) (image := image) pc4 (by decide) fd_bne_flag4 rfl
    obtain ⟨pc5, reg5, mem5⟩ := bne_state t4 .x7 .x0 256
    have gpre2 := (gpre.thenDo gc4).thenDo gbne2
    by_cases hsm : BitVec.ult (BitVec.sshiftRight d4.1 18 + 1#64) 2#64 = true
    · have ⟨hlo, hhi'⟩ := (small_iff d4.1).mp hsm
      have pc5' : t5.pc = BitVec.ofNat 64 (4096 + 4 * 157) := by
        rw [pc5, t4x7, if_pos hsm, t4x0, if_pos (by decide), pc4]; decide
      have hblank : ∀ i : Fin 4, i.val ≠ 0 →
          t5.getMem (BitVec.ofNat 64 (2097152 + 8 * (1 + 4 * 4) + 8 * i.val)) = 0#64 := by
        intro i _
        rw [mem5, congrFun mem4, mem3, congrFun mem2, congrFun mem1, mem0]
        exact blank_init hp1 hp4 (by omega) B i
      obtain ⟨fin, haltD, hout⟩ := halts_det hp1 hp4 (by omega) (by omega) t5 pc5'
        (by rw [reg5 .x5, t4x5]) (by rw [reg5 .x10, t4x10]) (by rw [reg5 .x11, t4x11]) hblank
      have hall := HaltsAt.of_run gpre2 haltD
      have hexec := hall.exec (W := 135) (by omega)
      dsimp only
      rw [hexec]
      refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
      rw [hout, reg5 .x1, t4x1, ← hdet_int]
      exact cramer_short (by omega) (by omega) B input.1 (by omega) (by omega)
    · have hnsm : ¬(-2 ^ 18 ≤ d4.1.toInt ∧ d4.1.toInt < 2 ^ 18) := fun h => hsm ((small_iff d4.1).mpr h)
      have hbig : 2 ^ 18 ≤ |B.det| := by rw [hdet_int, abs_eq_max_neg]; omega
      have pc5' : t5.pc = BitVec.ofNat 64 (4096 + 4 * 94) := by
        rw [pc5, t4x7, if_neg hsm, t4x0, if_neg (by decide), pc4]; decide
      obtain ⟨fin, haltC, hout⟩ := halts_col4 hp1 hp4 B hB t5 pc5'
        (by rw [reg5 .x5, t4x5]) (by rw [reg5 .x10, t4x10]) (by rw [reg5 .x11, t4x11])
        (by rw [reg5 .x6, t4x6]) (by rw [reg5 .x12, t4x12]) (by rw [reg5 .x22, t4x22]) (by rw [reg5 .x26, t4x26])
      have hall := HaltsAt.of_run gpre2 haltC
      have hexec := hall.exec (W := 135) (by omega)
      dsimp only
      rw [hexec]
      refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
      rw [hout]
      exact col_short (by omega) (by omega) B input.1 hB hbig
  · have hbig : 2 ^ 18 ≤ |B.det| := by
      have := hex.2 hhi
      have : (2 : ℤ) ^ 18 ≤ 2 ^ 63 := by norm_num
      linarith
    have pc3' : t3.pc = BitVec.ofNat 64 (4096 + 4 * 94) := by
      rw [pc3, t2x7, t2x2, if_pos hhi, pc2]; decide
    obtain ⟨fin, haltC, hout⟩ := halts_col4 hp1 hp4 B hB t3 pc3'
      (by rw [reg3 .x5, t2x5]) (by rw [reg3 .x10, t2x10]) (by rw [reg3 .x11, t2x11])
      (by rw [reg3 .x6, t2x6]) (by rw [reg3 .x12, t2x12]) (by rw [reg3 .x22, t2x22]) (by rw [reg3 .x26, t2x26])
    have hall := HaltsAt.of_run gpre haltC
    have hexec := hall.exec (W := 135) (by omega)
    dsimp only
    rw [hexec]
    refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
    rw [hout]
    exact col_short (by omega) (by omega) B input.1 hB hbig

private theorem run_k3 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hkp : 3 ≤ p) (B : Basis 3)
    (input : RiscvDimensionInput p B) :
    let res := execute image 135 (riscvDimensionInitial p image B 8544 11586 1)
      (some (dimensionRegions p 3 image 8544 11586 1))
    res.exit = .success ∧
      HermiteShortVector 11586 1 B (riscvDimensionOutput p 3 11586 1 res.state) ∧
      res.cycles ≤ 135 := by
  let r := dimensionRegions p 3 image 8544 11586 1
  let s := riscvDimensionInitial p image B 8544 11586 1
  have hB : ∀ i j, |B i j| ≤ 131071 := entry_bound_of_pos hp1 hp4 B input
  have hil : inputLimbs p = 1 := inputLimbs_one hp1 hp4
  have hmem (i j : Fin 3) (addr : Word)
      (ha : addr = BitVec.ofNat 64 (2097152 + 8 * (3 * i.val + j.val + 1))) :
      s.getMem addr = BitVec.ofInt 64 (B i j) := init_word image B 8544 11586 1 hp4 hkp hil i j addr ha
  obtain ⟨t0, g0, pc0, x10_0, x11_0, x12_0, x0_0, mem0⟩ := dispatch_step (p := p) (by omega) B
  simp only [show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at pc0
  rw [outBase_eq hp1 hp4] at x11_0
  obtain ⟨go1, pc1, reg1, mem1⟩ := seg_B r image seg_o1a 99 t0 sha_o1a dec_o1a (by decide) pc0
  rw [len_o1a, cyc_o1a] at go1; rw [len_o1a] at pc1
  let t1 := seg_o1a.foldl execInstrBr t0
  have evo1 := eval_o1a t0.getMem t0.getReg
  have t1x5 : t1.getReg .x5 = 3#64 := by rw [congrFun reg1 .x5, evo1.1, x0_0]; decide
  have t1x12 : t1.getReg .x12 = 3#64 := by rw [congrFun reg1 .x12, evo1.2.2.2, x12_0]
  have t1x10 : t1.getReg .x10 = 2097152#64 := by rw [congrFun reg1 .x10, evo1.2.1, x10_0]
  have t1x11 : t1.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 3 * 3)) := by
    rw [congrFun reg1 .x11, evo1.2.2.1, x11_0]
  let t2 := execInstrBr t1 (.BEQ .x12 .x5 96)
  have gbeq := beq_run (r := r) (image := image) pc1 (by decide) fd_beq_k3 rfl
  obtain ⟨pc2, reg2, mem2⟩ := beq_state t1 .x12 .x5 96
  have pc2' : t2.pc = BitVec.ofNat 64 (4096 + 4 * 124) := by
    rw [pc2, t1x12, t1x5, if_pos rfl, pc1]; decide
  have hld3 : ∀ off ∈ loadOffsets seg_a3, usable r image ((2097152#64 : Word) + signExtend12 off) false := by
    intro off hoff
    simp only [seg_a3, loadOffsets, List.filterMap, List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact usable_in_off hp1 hp4 (by omega) 8 1 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 16 2 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 24 3 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 32 4 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 40 5 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 48 6 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 56 7 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 64 8 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 72 9 (by omega) (by omega) (by decide)
  obtain ⟨ga3, pc3, reg3, mem3⟩ := seg_A r image 2097152#64 seg_a3 124 t2 sha_a3 hld3 dec_a3 (by decide) pc2'
    (by rw [reg2 .x10, t1x10])
  rw [len_a3, cyc_a3] at ga3; rw [len_a3] at pc3
  let t3 := seg_a3.foldl execInstrBr t2
  have eva3 := eval_a3 t2.getMem t2.getReg (by rw [reg2 .x10, t1x10])
  have t2mem : t2.getMem = s.getMem := by funext a; rw [mem2 a, congrFun mem1 a, mem0]
  have t3x1 : t3.getReg .x1 = BitVec.ofInt 64 B.det := by
    rw [congrFun reg3 .x1, eva3.2.2.2.1, t2mem,
      hmem 0 0 _ (by decide), hmem 0 1 _ (by decide), hmem 0 2 _ (by decide),
      hmem 1 0 _ (by decide), hmem 1 1 _ (by decide), hmem 1 2 _ (by decide),
      hmem 2 0 _ (by decide), hmem 2 1 _ (by decide), hmem 2 2 _ (by decide)]
    exact det3Word_ofInt B
  have t3x6 : t3.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by
    rw [congrFun reg3 .x6, eva3.1, t2mem, hmem 0 0 _ (by decide)]
  have t3x12 : t3.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by
    rw [congrFun reg3 .x12, eva3.2.1, t2mem, hmem 1 0 _ (by decide)]
  have t3x15 : t3.getReg .x15 = BitVec.ofInt 64 (B 2 0) := by
    rw [congrFun reg3 .x15, eva3.2.2.1, t2mem, hmem 2 0 _ (by decide)]
  have t3x11 : t3.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 3 * 3)) := by
    rw [congrFun reg3 .x11, eva3.2.2.2.2.1, reg2 .x11, t1x11]
  have t3x0 : t3.getReg .x0 = 0#64 := rfl
  obtain ⟨gb3, pc4, reg4, mem4⟩ := seg_B r image seg_b3 147 t3 sha_b3 dec_b3 (by decide) pc3
  rw [len_b3, cyc_b3] at gb3; rw [len_b3] at pc4
  let t4 := seg_b3.foldl execInstrBr t3
  have evb3 := eval_b3 t3.getMem t3.getReg t3x0
  have t4x5 : t4.getReg .x5 = 1#64 := by rw [congrFun reg4 .x5, evb3.1]
  have t4x10 : t4.getReg .x10 = 0#64 := by rw [congrFun reg4 .x10, evb3.2.1]
  have t4x0 : t4.getReg .x0 = 0#64 := rfl
  have t4x1 : t4.getReg .x1 = BitVec.ofInt 64 B.det := by rw [congrFun reg4 .x1, evb3.2.2.2.1, t3x1]
  have t4x6 : t4.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by rw [congrFun reg4 .x6, evb3.2.2.2.2.1, t3x6]
  have t4x11 : t4.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 3 * 3)) := by
    rw [congrFun reg4 .x11, evb3.2.2.2.2.2.1, t3x11]
  have t4x12 : t4.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by rw [congrFun reg4 .x12, evb3.2.2.2.2.2.2.1, t3x12]
  have t4x15 : t4.getReg .x15 = BitVec.ofInt 64 (B 2 0) := by rw [congrFun reg4 .x15, evb3.2.2.2.2.2.2.2.1, t3x15]
  have t4x7 : t4.getReg .x7 = (if BitVec.ult (BitVec.sshiftRight (BitVec.ofInt 64 B.det) 18 + 1#64) 2#64 then 1#64 else 0#64) := by
    rw [congrFun reg4 .x7, evb3.2.2.2.2.2.2.2.2, t3x1]
  let t5 := execInstrBr t4 (.BNE .x7 .x0 20)
  have gbne := bne_run (r := r) (image := image) pc4 (by decide) fd_bne_flag3 rfl
  obtain ⟨pc5, reg5, mem5⟩ := bne_state t4 .x7 .x0 20
  have gpre := ((((g0.thenDo go1).thenDo gbeq).thenDo ga3).thenDo gb3).thenDo gbne
  have hdet_int : (BitVec.ofInt 64 B.det).toInt = B.det := toInt_ofInt_small B.det (det3_bound B hB)
  by_cases hsm : BitVec.ult (BitVec.sshiftRight (BitVec.ofInt 64 B.det) 18 + 1#64) 2#64 = true
  · have ⟨hlo, hhi'⟩ := (small_iff (BitVec.ofInt 64 B.det)).mp hsm
    rw [hdet_int] at hlo hhi'
    have pc5' : t5.pc = BitVec.ofNat 64 (4096 + 4 * 157) := by
      rw [pc5, t4x7, if_pos hsm, t4x0, if_pos (by decide), pc4]; decide
    have hblank : ∀ i : Fin 3, i.val ≠ 0 →
        t5.getMem (BitVec.ofNat 64 (2097152 + 8 * (1 + 3 * 3) + 8 * i.val)) = 0#64 := by
      intro i _
      rw [mem5, congrFun mem4, congrFun mem3, t2mem]
      exact blank_init hp1 hp4 (by omega) B i
    obtain ⟨fin, haltD, hout⟩ := halts_det hp1 hp4 (by omega) (by omega) t5 pc5'
      (by rw [reg5 .x5, t4x5]) (by rw [reg5 .x10, t4x10]) (by rw [reg5 .x11, t4x11]) hblank
    have hall := HaltsAt.of_run gpre haltD
    have hexec := hall.exec (W := 135) (by omega)
    dsimp only
    rw [hexec]
    refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
    rw [hout, reg5 .x1, t4x1, hdet_int]
    exact cramer_short (by omega) (by omega) B input.1 (by omega) (by omega)
  · have hnsm : ¬(-2 ^ 18 ≤ B.det ∧ B.det < 2 ^ 18) := by
      intro h; rw [← hdet_int] at h; exact hsm ((Arith.small_iff _).mpr h)
    have hbig : 2 ^ 18 ≤ |B.det| := by rw [abs_eq_max_neg]; omega
    have pc5' : t5.pc = BitVec.ofNat 64 (4096 + 4 * 153) := by
      rw [pc5, t4x7, if_neg hsm, t4x0, if_neg (by decide), pc4]; decide
    obtain ⟨fin, haltC, hout⟩ := halts_col3 hp1 hp4 B hB t5 pc5'
      (by rw [reg5 .x5, t4x5]) (by rw [reg5 .x10, t4x10]) (by rw [reg5 .x11, t4x11])
      (by rw [reg5 .x6, t4x6]) (by rw [reg5 .x12, t4x12]) (by rw [reg5 .x15, t4x15])
    have hall := HaltsAt.of_run gpre haltC
    have hexec := hall.exec (W := 135) (by omega)
    dsimp only
    rw [hexec]
    refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
    rw [hout]
    exact col_short (by omega) (by omega) B input.1 hB hbig

private theorem run_k2 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hkp : 2 ≤ p) (B : Basis 2)
    (input : RiscvDimensionInput p B) :
    let res := execute image 135 (riscvDimensionInitial p image B 8544 11586 1)
      (some (dimensionRegions p 2 image 8544 11586 1))
    res.exit = .success ∧
      HermiteShortVector 11586 1 B (riscvDimensionOutput p 2 11586 1 res.state) ∧
      res.cycles ≤ 135 := by
  let r := dimensionRegions p 2 image 8544 11586 1
  let s := riscvDimensionInitial p image B 8544 11586 1
  have hB : ∀ i j, |B i j| ≤ 131071 := entry_bound_of_pos hp1 hp4 B input
  have hil : inputLimbs p = 1 := inputLimbs_one hp1 hp4
  have hmem (i j : Fin 2) (addr : Word)
      (ha : addr = BitVec.ofNat 64 (2097152 + 8 * (2 * i.val + j.val + 1))) :
      s.getMem addr = BitVec.ofInt 64 (B i j) := init_word image B 8544 11586 1 hp4 hkp hil i j addr ha
  obtain ⟨t0, g0, pc0, x10_0, x11_0, x12_0, x0_0, mem0⟩ := dispatch_step (p := p) (by omega) B
  simp only [show (2 : Nat) ≠ 4 by decide, ↓reduceIte] at pc0
  rw [outBase_eq hp1 hp4] at x11_0
  obtain ⟨go1, pc1, reg1, mem1⟩ := seg_B r image seg_o1a 99 t0 sha_o1a dec_o1a (by decide) pc0
  rw [len_o1a, cyc_o1a] at go1; rw [len_o1a] at pc1
  let t1 := seg_o1a.foldl execInstrBr t0
  have evo1 := eval_o1a t0.getMem t0.getReg
  have t1x5 : t1.getReg .x5 = 3#64 := by rw [congrFun reg1 .x5, evo1.1, x0_0]; decide
  have t1x12 : t1.getReg .x12 = 2#64 := by rw [congrFun reg1 .x12, evo1.2.2.2, x12_0]
  have t1x10 : t1.getReg .x10 = 2097152#64 := by rw [congrFun reg1 .x10, evo1.2.1, x10_0]
  have t1x11 : t1.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 2 * 2)) := by
    rw [congrFun reg1 .x11, evo1.2.2.1, x11_0]
  let t2 := execInstrBr t1 (.BEQ .x12 .x5 96)
  have gbeq1 := beq_run (r := r) (image := image) pc1 (by decide) fd_beq_k3 rfl
  obtain ⟨pc2, reg2, mem2⟩ := beq_state t1 .x12 .x5 96
  have pc2' : t2.pc = BitVec.ofNat 64 (4096 + 4 * 101) := by
    rw [pc2, t1x12, t1x5, if_neg (by decide), pc1]; decide
  obtain ⟨go2, pc3, reg3, mem3⟩ := seg_B r image seg_o1b 101 t2 sha_o1b dec_o1b (by decide) pc2'
  rw [len_o1b, cyc_o1b] at go2; rw [len_o1b] at pc3
  let t3 := seg_o1b.foldl execInstrBr t2
  have evo2 := eval_o1b t2.getMem t2.getReg
  have t3x5 : t3.getReg .x5 = 2#64 := by rw [congrFun reg3 .x5, evo2.1, show t2.getReg .x0 = 0#64 from rfl]; decide
  have t3x12 : t3.getReg .x12 = 2#64 := by rw [congrFun reg3 .x12, evo2.2.2.2, reg2 .x12, t1x12]
  have t3x10 : t3.getReg .x10 = 2097152#64 := by rw [congrFun reg3 .x10, evo2.2.1, reg2 .x10, t1x10]
  have t3x11 : t3.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 2 * 2)) := by
    rw [congrFun reg3 .x11, evo2.2.2.1, reg2 .x11, t1x11]
  let t4 := execInstrBr t3 (.BEQ .x12 .x5 24)
  have gbeq2 := beq_run (r := r) (image := image) pc3 (by decide) fd_beq_k2 rfl
  obtain ⟨pc4, reg4, mem4⟩ := beq_state t3 .x12 .x5 24
  have pc4' : t4.pc = BitVec.ofNat 64 (4096 + 4 * 108) := by
    rw [pc4, t3x12, t3x5, if_pos rfl, pc3]; decide
  have hld2 : ∀ off ∈ loadOffsets seg_a2, usable r image ((2097152#64 : Word) + signExtend12 off) false := by
    intro off hoff
    simp only [seg_a2, loadOffsets, List.filterMap, List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl
    · exact usable_in_off hp1 hp4 (by omega) 8 1 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 16 2 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 24 3 (by omega) (by omega) (by decide)
    · exact usable_in_off hp1 hp4 (by omega) 32 4 (by omega) (by omega) (by decide)
  obtain ⟨ga2, pc5, reg5, mem5⟩ := seg_A r image 2097152#64 seg_a2 108 t4 sha_a2 hld2 dec_a2 (by decide) pc4'
    (by rw [reg4 .x10, t3x10])
  rw [len_a2, cyc_a2] at ga2; rw [len_a2] at pc5
  let t5 := seg_a2.foldl execInstrBr t4
  have eva2 := eval_a2 t4.getMem t4.getReg (by rw [reg4 .x10, t3x10])
  have t4mem : t4.getMem = s.getMem := by
    funext a; rw [mem4 a, congrFun mem3 a, mem2 a, congrFun mem1 a, mem0]
  have t5x1 : t5.getReg .x1 = BitVec.ofInt 64 B.det := by
    rw [congrFun reg5 .x1, eva2.2.2.1, t4mem,
      hmem 0 0 _ (by decide), hmem 1 1 _ (by decide), hmem 0 1 _ (by decide), hmem 1 0 _ (by decide),
      minor_ofInt, ← det2_eq B]
  have t5x6 : t5.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by
    rw [congrFun reg5 .x6, eva2.1, t4mem, hmem 0 0 _ (by decide)]
  have t5x12 : t5.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by
    rw [congrFun reg5 .x12, eva2.2.1, t4mem, hmem 1 0 _ (by decide)]
  have t5x11 : t5.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 2 * 2)) := by
    rw [congrFun reg5 .x11, eva2.2.2.2.1, reg4 .x11, t3x11]
  have t5x0 : t5.getReg .x0 = 0#64 := rfl
  obtain ⟨gb2, pc6, reg6, mem6⟩ := seg_B r image seg_b2 115 t5 sha_b2 dec_b2 (by decide) pc5
  rw [len_b2, cyc_b2] at gb2; rw [len_b2] at pc6
  let t6 := seg_b2.foldl execInstrBr t5
  have evb2 := eval_b2 t5.getMem t5.getReg t5x0
  have t6x5 : t6.getReg .x5 = 1#64 := by rw [congrFun reg6 .x5, evb2.1]
  have t6x10 : t6.getReg .x10 = 0#64 := by rw [congrFun reg6 .x10, evb2.2.1]
  have t6x0 : t6.getReg .x0 = 0#64 := rfl
  have t6x1 : t6.getReg .x1 = BitVec.ofInt 64 B.det := by rw [congrFun reg6 .x1, evb2.2.2.2.1, t5x1]
  have t6x6 : t6.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by rw [congrFun reg6 .x6, evb2.2.2.2.2.1, t5x6]
  have t6x11 : t6.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 2 * 2)) := by
    rw [congrFun reg6 .x11, evb2.2.2.2.2.2.1, t5x11]
  have t6x12 : t6.getReg .x12 = BitVec.ofInt 64 (B 1 0) := by rw [congrFun reg6 .x12, evb2.2.2.2.2.2.2.1, t5x12]
  have t6x7 : t6.getReg .x7 = (if BitVec.ult (BitVec.sshiftRight (BitVec.ofInt 64 B.det) 18 + 1#64) 2#64 then 1#64 else 0#64) := by
    rw [congrFun reg6 .x7, evb2.2.2.2.2.2.2.2, t5x1]
  let t7 := execInstrBr t6 (.BNE .x7 .x0 148)
  have gbne := bne_run (r := r) (image := image) pc6 (by decide) fd_bne_flag2 rfl
  obtain ⟨pc7, reg7, mem7⟩ := bne_state t6 .x7 .x0 148
  have gpre := ((((((g0.thenDo go1).thenDo gbeq1).thenDo go2).thenDo gbeq2).thenDo ga2).thenDo gb2).thenDo gbne
  have hdet_int : (BitVec.ofInt 64 B.det).toInt = B.det := toInt_ofInt_small B.det (det2_bound B hB)
  by_cases hsm : BitVec.ult (BitVec.sshiftRight (BitVec.ofInt 64 B.det) 18 + 1#64) 2#64 = true
  · have ⟨hlo, hhi'⟩ := (small_iff (BitVec.ofInt 64 B.det)).mp hsm
    rw [hdet_int] at hlo hhi'
    have pc7' : t7.pc = BitVec.ofNat 64 (4096 + 4 * 157) := by
      rw [pc7, t6x7, if_pos hsm, t6x0, if_pos (by decide), pc6]; decide
    have hblank : ∀ i : Fin 2, i.val ≠ 0 →
        t7.getMem (BitVec.ofNat 64 (2097152 + 8 * (1 + 2 * 2) + 8 * i.val)) = 0#64 := by
      intro i _
      rw [mem7, congrFun mem6, congrFun mem5, t4mem]
      exact blank_init hp1 hp4 (by omega) B i
    obtain ⟨fin, haltD, hout⟩ := halts_det hp1 hp4 (by omega) (by omega) t7 pc7'
      (by rw [reg7 .x5, t6x5]) (by rw [reg7 .x10, t6x10]) (by rw [reg7 .x11, t6x11]) hblank
    have hall := HaltsAt.of_run gpre haltD
    have hexec := hall.exec (W := 135) (by omega)
    dsimp only
    rw [hexec]
    refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
    rw [hout, reg7 .x1, t6x1, hdet_int]
    exact cramer_short (by omega) (by omega) B input.1 (by omega) (by omega)
  · have hnsm : ¬(-2 ^ 18 ≤ B.det ∧ B.det < 2 ^ 18) := by
      intro h; rw [← hdet_int] at h; exact hsm ((Arith.small_iff _).mpr h)
    have hbig : 2 ^ 18 ≤ |B.det| := by rw [abs_eq_max_neg]; omega
    have pc7' : t7.pc = BitVec.ofNat 64 (4096 + 4 * 121) := by
      rw [pc7, t6x7, if_neg hsm, t6x0, if_neg (by decide), pc6]; decide
    obtain ⟨fin, haltC, hout⟩ := halts_col2 hp1 hp4 B hB t7 pc7'
      (by rw [reg7 .x5, t6x5]) (by rw [reg7 .x10, t6x10]) (by rw [reg7 .x11, t6x11])
      (by rw [reg7 .x6, t6x6]) (by rw [reg7 .x12, t6x12])
    have hall := HaltsAt.of_run gpre haltC
    have hexec := hall.exec (W := 135) (by omega)
    dsimp only
    rw [hexec]
    refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
    rw [hout]
    exact col_short (by omega) (by omega) B input.1 hB hbig

private theorem run_k1 {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) (hkp : 1 ≤ p) (B : Basis 1)
    (input : RiscvDimensionInput p B) :
    let res := execute image 135 (riscvDimensionInitial p image B 8544 11586 1)
      (some (dimensionRegions p 1 image 8544 11586 1))
    res.exit = .success ∧
      HermiteShortVector 11586 1 B (riscvDimensionOutput p 1 11586 1 res.state) ∧
      res.cycles ≤ 135 := by
  let r := dimensionRegions p 1 image 8544 11586 1
  let s := riscvDimensionInitial p image B 8544 11586 1
  have hB : ∀ i j, |B i j| ≤ 131071 := entry_bound_of_pos hp1 hp4 B input
  have hil : inputLimbs p = 1 := inputLimbs_one hp1 hp4
  have hmem0 : s.getMem 2097160#64 = BitVec.ofInt 64 (B 0 0) :=
    init_word image B 8544 11586 1 hp4 hkp hil 0 0 2097160#64 (by decide)
  obtain ⟨t0, g0, pc0, x10_0, x11_0, x12_0, x0_0, mem0⟩ := dispatch_step (p := p) (by omega) B
  simp only [show (1 : Nat) ≠ 4 by decide, ↓reduceIte] at pc0
  rw [outBase_eq hp1 hp4] at x11_0
  obtain ⟨go1, pc1, reg1, mem1⟩ := seg_B r image seg_o1a 99 t0 sha_o1a dec_o1a (by decide) pc0
  rw [len_o1a, cyc_o1a] at go1; rw [len_o1a] at pc1
  let t1 := seg_o1a.foldl execInstrBr t0
  have evo1 := eval_o1a t0.getMem t0.getReg
  have t1x5 : t1.getReg .x5 = 3#64 := by rw [congrFun reg1 .x5, evo1.1, x0_0]; decide
  have t1x12 : t1.getReg .x12 = 1#64 := by rw [congrFun reg1 .x12, evo1.2.2.2, x12_0]
  have t1x10 : t1.getReg .x10 = 2097152#64 := by rw [congrFun reg1 .x10, evo1.2.1, x10_0]
  have t1x11 : t1.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 1 * 1)) := by
    rw [congrFun reg1 .x11, evo1.2.2.1, x11_0]
  let t2 := execInstrBr t1 (.BEQ .x12 .x5 96)
  have gbeq1 := beq_run (r := r) (image := image) pc1 (by decide) fd_beq_k3 rfl
  obtain ⟨pc2, reg2, mem2⟩ := beq_state t1 .x12 .x5 96
  have pc2' : t2.pc = BitVec.ofNat 64 (4096 + 4 * 101) := by
    rw [pc2, t1x12, t1x5, if_neg (by decide), pc1]; decide
  obtain ⟨go2, pc3, reg3, mem3⟩ := seg_B r image seg_o1b 101 t2 sha_o1b dec_o1b (by decide) pc2'
  rw [len_o1b, cyc_o1b] at go2; rw [len_o1b] at pc3
  let t3 := seg_o1b.foldl execInstrBr t2
  have evo2 := eval_o1b t2.getMem t2.getReg
  have t3x5 : t3.getReg .x5 = 2#64 := by rw [congrFun reg3 .x5, evo2.1, show t2.getReg .x0 = 0#64 from rfl]; decide
  have t3x12 : t3.getReg .x12 = 1#64 := by rw [congrFun reg3 .x12, evo2.2.2.2, reg2 .x12, t1x12]
  have t3x10 : t3.getReg .x10 = 2097152#64 := by rw [congrFun reg3 .x10, evo2.2.1, reg2 .x10, t1x10]
  have t3x11 : t3.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 1 * 1)) := by
    rw [congrFun reg3 .x11, evo2.2.2.1, reg2 .x11, t1x11]
  let t4 := execInstrBr t3 (.BEQ .x12 .x5 24)
  have gbeq2 := beq_run (r := r) (image := image) pc3 (by decide) fd_beq_k2 rfl
  obtain ⟨pc4, reg4, mem4⟩ := beq_state t3 .x12 .x5 24
  have pc4' : t4.pc = BitVec.ofNat 64 (4096 + 4 * 103) := by
    rw [pc4, t3x12, t3x5, if_neg (by decide), pc3]; decide
  have hld1 : ∀ off ∈ loadOffsets seg_k1a, usable r image ((2097152#64 : Word) + signExtend12 off) false := by
    intro off hoff
    simp only [seg_k1a, loadOffsets, List.filterMap, List.mem_cons, List.not_mem_nil, or_false] at hoff
    subst hoff
    exact usable_in_off hp1 hp4 (by omega) 8 1 (by omega) (by omega) (by decide)
  obtain ⟨gk1a, pc5, reg5, mem5⟩ := seg_A r image 2097152#64 seg_k1a 103 t4 sha_k1a hld1 dec_k1a (by decide) pc4'
    (by rw [reg4 .x10, t3x10])
  rw [len_k1a, cyc_k1a] at gk1a; rw [len_k1a] at pc5
  let t5 := seg_k1a.foldl execInstrBr t4
  have evk1a := eval_k1a t4.getMem t4.getReg (by rw [reg4 .x10, t3x10])
  have t4mem : t4.getMem = s.getMem := by
    funext a; rw [mem4 a, congrFun mem3 a, mem2 a, congrFun mem1 a, mem0]
  have t5x6 : t5.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by
    rw [congrFun reg5 .x6, evk1a.1, t4mem, hmem0]
  have t5x11 : t5.getReg .x11 = BitVec.ofNat 64 (2097152 + 8 * (1 + 1 * 1)) := by
    rw [congrFun reg5 .x11, evk1a.2.1, reg4 .x11, t3x11]
  have hu0 : usable r image (t5.getReg .x11 + signExtend12 0) true := by
    rw [t5x11, show signExtend12 0 = BitVec.ofNat 64 (8 * 0) by decide]
    exact usable_out hp1 hp4 (by omega) 0 (by omega)
  let t6 := execInstrBr t5 (.SD .x11 .x6 0)
  have gsd1 := sd_run (r := r) (image := image) pc5 (by decide) fd_sd1 hu0
  obtain ⟨pc6, reg6, mem6⟩ := sd_state t5 .x6 0
  have pc6' : t6.pc = BitVec.ofNat 64 (4096 + 4 * 105) := by rw [pc6, pc5, pc_succ]
  obtain ⟨gk1b, pc7, reg7, mem7⟩ := seg_B r image seg_k1b 105 t6 sha_k1b dec_k1b (by decide) pc6'
  rw [len_k1b, cyc_k1b] at gk1b; rw [len_k1b] at pc7
  let t7 := seg_k1b.foldl execInstrBr t6
  have evk1b := eval_k1b t6.getMem t6.getReg rfl
  have t7x5 : t7.getReg .x5 = 1#64 := by rw [congrFun reg7 .x5, evk1b.1]
  have t7x10 : t7.getReg .x10 = 0#64 := by rw [congrFun reg7 .x10, evk1b.2]
  have hall := HaltsAt.of_run (((((((g0.thenDo go1).thenDo gbeq1).thenDo go2).thenDo gbeq2).thenDo gk1a).thenDo gsd1).thenDo gk1b)
    (HaltsAt.ecall (fetch_ok pc7 (by decide) fd_ecall1) t7x5 t7x10)
  have hexec := hall.exec (W := 135) (by omega)
  dsimp only
  rw [hexec]
  refine ⟨rfl, ?_, mk_cycles_le (by omega)⟩
  have hout : riscvDimensionOutput p 1 11586 1 t7 = cramerVec (by omega) B.det := by
    funext i
    fin_cases i
    unfold riscvDimensionOutput cramerVec
    rw [outputLimbs_one hp1 hp4, outBase_eq hp1 hp4]
    simp only [decodeSigned, Nat.mul_one, Nat.add_zero, Fin.val_zero, Nat.mul_zero, ↓reduceIte]
    rw [congrFun mem7, mem6, t5x11, show signExtend12 0 = 0#64 by decide, BitVec.add_zero,
      if_pos rfl, t5x6, Matrix.det_fin_one]
    exact toInt_ofInt_small (B 0 0) (by have := hB 0 0; linarith [show (131071 : ℤ) ≤ 2 ^ 62 by norm_num])
  rw [hout]
  have hdet1 : |B.det| ≤ 131071 := by rw [Matrix.det_fin_one]; exact hB 0 0
  have hdet1' := abs_le.mp hdet1
  exact cramer_short (by omega) (by omega) B input.1 (by omega) (by omega)

/-- Unified deterministic execution proof for every `1 ≤ k ≤ p ≤ 4`. -/
theorem run_all {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp4 : p ≤ 4) (B : Basis k)
    (input : RiscvDimensionInput p B) :
    let res := execute image 135 (riscvDimensionInitial p image B 8544 11586 1)
      (some (dimensionRegions p k image 8544 11586 1))
    res.exit = .success ∧
      HermiteShortVector 11586 1 B (riscvDimensionOutput p k 11586 1 res.state) ∧
      res.cycles ≤ 135 := by
  have hp1 : 1 ≤ p := by omega
  have hk4 : k ≤ 4 := by omega
  match k, hk, hkp, hk4, B, input with
  | 1, _, hkp, _, B, input => exact run_k1 hp1 hp4 hkp B input
  | 2, _, hkp, _, B, input => exact run_k2 hp1 hp4 hkp B input
  | 3, _, hkp, _, B, input => exact run_k3 hp1 hp4 hkp B input
  | 4, _, hkp, _, B, input => exact run_k4 hp1 hp4 hkp B input

end HermiteSVP.Cramer
