import RiscvMachine
import RiscvCandidate.Execution

/-!
# Relocatable RV64IM Code Slices and Verified Instruction Encoder

Provides:
- `pcAt idx`: byte address `0x1000 + 4 * idx` as a `BitVec 64`.
- `SliceAt image base instrs`: asserts that decoded instruction list `instrs` resides
  at instruction indices `[base, base + instrs.length)` in `image.code` with
  `base + instrs.length ≤ 2 ^ 40`.
- Structural combinators (`fetch_of_slice`, `SliceAt.subslice`, `SliceAt.append`,
  `SliceAt.left`, `SliceAt.right`) so subroutines are verified completely independently
  of their final placement in `image.code`.
- `encodeInstr` / `encodeInstr?` / `encodeProgram`: RV64IM 32-bit word encoder covering
  RV64I + RV64M base instructions (all ALU, shifts, loads/stores, branches, jumps,
  `LUI`, `AUIPC`, `ECALL`, `EBREAK`) with `decode_encodeInstr?` and `sliceAt_of_encodeProgram`,
  eliminating per-PC `by decide` fetch tables.
-/

namespace Submission.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- Section 1: Program counter addressing & SliceAt
-- =====================================================================

/-- Byte PC corresponding to 0-based instruction index `idx`. -/
abbrev pcAt (idx : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1000 + 4 * idx)

theorem pcAt_succ (idx : Nat) : pcAt idx + 4 = pcAt (idx + 1) := by
  change BitVec.ofNat 64 (0x1000 + 4 * idx) + BitVec.ofNat 64 4 =
    BitVec.ofNat 64 (0x1000 + 4 * (idx + 1))
  rw [← BitVec.ofNat_add]
  congr 1

theorem pcAt_add_bytes (idx k : Nat) :
    pcAt idx + BitVec.ofNat 64 (4 * k) = pcAt (idx + k) := by
  change BitVec.ofNat 64 (0x1000 + 4 * idx) + BitVec.ofNat 64 (4 * k) =
    BitVec.ofNat 64 (0x1000 + 4 * (idx + k))
  rw [← BitVec.ofNat_add]
  congr 1
  omega

/-- Decoded instruction list `instrs` sits at indices `[base, base + instrs.length)` in
`image.code`, with every index `< 2 ^ 40` so PC arithmetic does not wrap. -/
def SliceAt (image : Image) (base : Nat) (instrs : List Instruction) : Prop :=
  base + instrs.length ≤ 2 ^ 40 ∧
  ∀ k, (hk : k < instrs.length) →
    (image.code[base + k]?).bind decodeInstruction = some instrs[k]

theorem SliceAt.bound {image : Image} {base : Nat} {instrs : List Instruction}
    (h : SliceAt image base instrs) : base + instrs.length ≤ 2 ^ 40 :=
  h.1

theorem SliceAt.idx_lt {image : Image} {base k : Nat} {instrs : List Instruction}
    (h : SliceAt image base instrs) (hk : k < instrs.length) :
    base + k < 2 ^ 40 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk base) h.1

theorem SliceAt.decoded_at {image : Image} {base k : Nat} {instrs : List Instruction}
    (h : SliceAt image base instrs) (hk : k < instrs.length) :
    (image.code[base + k]?).bind decodeInstruction = some instrs[k] :=
  h.2 k hk

/-- Fetch the `k`-th instruction of a `SliceAt` block when `state.pc = pcAt (base + k)`. -/
theorem fetch_of_slice {image : Image} {base k : Nat} {instrs : List Instruction}
    {state : State} (hslice : SliceAt image base instrs) (hk : k < instrs.length)
    (hpc : state.pc = pcAt (base + k)) :
    fetch image state = some instrs[k] :=
  fetch_of_code image state (base + k) instrs[k] (hslice.idx_lt hk) hpc (hslice.decoded_at hk)

/-- Variant of `fetch_of_slice` naming the expected instruction explicitly. -/
theorem SliceAt.fetch_eq {image : Image} {base k : Nat} {instrs : List Instruction}
    {state : State} {instr : Instruction}
    (hslice : SliceAt image base instrs) (hk : k < instrs.length)
    (heq : instrs[k] = instr) (hpc : state.pc = pcAt (base + k)) :
    fetch image state = some instr :=
  heq ▸ fetch_of_slice hslice hk hpc

theorem SliceAt.nil (image : Image) {base : Nat} (hb : base ≤ 2 ^ 40) :
    SliceAt image base [] :=
  ⟨hb, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

theorem SliceAt.singleton {image : Image} {base : Nat} {instr : Instruction}
    (hb : base < 2 ^ 40)
    (hdec : (image.code[base]?).bind decodeInstruction = some instr) :
    SliceAt image base [instr] :=
  ⟨hb, fun k hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    exact hdec⟩

/-- Extract a contiguous subslice `[off, off + len)` of a `SliceAt` block. -/
theorem SliceAt.subslice {image : Image} {base off len : Nat} {instrs : List Instruction}
    (h : SliceAt image base instrs) (hbound : off + len ≤ instrs.length) :
    SliceAt image (base + off) ((instrs.drop off).take len) := by
  have hlen : ((instrs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨by rw [hlen]; have := h.1; omega, fun k hk => ?_⟩
  have hk_len : k < len := hlen ▸ hk
  have hk_tot : off + k < instrs.length := by omega
  have hidx : base + off + k = base + (off + k) := Nat.add_assoc base off k
  have helem : ((instrs.drop off).take len)[k] = instrs[off + k] := by
    rw [List.getElem_take, List.getElem_drop]
  rw [hidx, helem]
  exact h.2 (off + k) hk_tot

theorem SliceAt.of_subslice_eq {image : Image} {base off : Nat} {big sub : List Instruction}
    (h : SliceAt image base big) (hbound : off + sub.length ≤ big.length)
    (heq : (big.drop off).take sub.length = sub) :
    SliceAt image (base + off) sub :=
  heq ▸ h.subslice hbound

/-- Concatenate two adjacent `SliceAt` blocks. -/
theorem SliceAt.append {image : Image} {base : Nat} {xs ys : List Instruction}
    (hx : SliceAt image base xs) (hy : SliceAt image (base + xs.length) ys) :
    SliceAt image base (xs ++ ys) := by
  refine ⟨by rw [List.length_append, ← Nat.add_assoc]; exact hy.1, fun k hk => ?_⟩
  by_cases hlt : k < xs.length
  · rw [List.getElem_append_left hlt]
    exact hx.2 k hlt
  · have hge : xs.length ≤ k := Nat.le_of_not_lt hlt
    have hk' : k - xs.length < ys.length := by rw [List.length_append] at hk; omega
    rw [List.getElem_append_right hge]
    have hidx : base + k = base + xs.length + (k - xs.length) := by omega
    rw [hidx]
    exact hy.2 (k - xs.length) hk'

theorem SliceAt.left {image : Image} {base : Nat} {xs ys : List Instruction}
    (h : SliceAt image base (xs ++ ys)) : SliceAt image base xs := by
  refine ⟨by have := h.1; rw [List.length_append] at this; omega, fun k hk => ?_⟩
  have hk' : k < (xs ++ ys).length := by rw [List.length_append]; omega
  have hd := h.2 k hk'
  rw [List.getElem_append_left hk] at hd
  exact hd

theorem SliceAt.right {image : Image} {base : Nat} {xs ys : List Instruction}
    (h : SliceAt image base (xs ++ ys)) : SliceAt image (base + xs.length) ys := by
  refine ⟨by have := h.1; rw [List.length_append] at this; omega, fun k hk => ?_⟩
  have hk' : xs.length + k < (xs ++ ys).length := by rw [List.length_append]; omega
  have hd := h.2 (xs.length + k) hk'
  have hidx : base + (xs.length + k) = base + xs.length + k := (Nat.add_assoc base xs.length k).symm
  rw [hidx, List.getElem_append_right (Nat.le_add_right xs.length k)] at hd
  simp only [Nat.add_sub_cancel_left] at hd
  exact hd

-- =====================================================================
-- Section 2: BitVec extraction algebra for instruction encoding/decoding
-- =====================================================================

private theorem extractLsb'_self {n : Nat} (x : BitVec n) : x.extractLsb' 0 n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, decide_eq_true hi, Bool.true_and]

private theorem extractLsb'_append_low {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : start + len ≤ n) :
    (a ++ b).extractLsb' start len = b.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hlt : start + i < n := by omega
  simp only [hi, hlt, decide_true, Bool.true_and, ↓reduceIte]

private theorem extractLsb'_append_high {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : n ≤ start) :
    (a ++ b).extractLsb' start len = a.extractLsb' (start - n) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hnot : ¬(start + i < n) := by omega
  have hsub : start + i - n = start - n + i := by omega
  simp only [hi, hnot, decide_true, Bool.true_and, ↓reduceIte, hsub]

private theorem extractLsb'_append_adjacent {w : Nat} (x : BitVec w) (s k m : Nat) :
    x.extractLsb' (s + k) m ++ x.extractLsb' s k = x.extractLsb' s (m + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  conv_rhs => rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and]
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
  · have him : i - k < m := by omega
    have hidx : s + k + (i - k) = s + i := by omega
    simp only [hik, ↓reduceIte, BitVec.getLsbD_extractLsb', him, decide_true, Bool.true_and, hidx]

private theorem extractLsb'_bit0_zero {w : Nat} (x : BitVec w) (h0 : x.getLsbD 0 = false) :
    x.extractLsb' 0 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  rw [BitVec.getLsbD_extractLsb', Nat.add_zero, decide_eq_true hi, Bool.true_and, h0]
  rfl

-- =====================================================================
-- Section 3: RV64IM 32-bit Word Encoder & Decode-Encode Round-Trip
-- =====================================================================

/-- 5-bit register number matching `RiscvZkvm.Interpreter.regOfBits`. -/
def regBits (r : Reg) : BitVec 5 := BitVec.ofNat 5 r.toNat

theorem regOfBits_regBits (r : Reg) : regOfBits (regBits r) = r := by
  cases r <;> rfl

/-- Encode R-type instruction word. -/
def encodeR (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    BitVec 32 :=
  f7 ++ (regBits rs2 ++ (regBits rs1 ++ (f3 ++ (regBits rd ++ op))))

/-- Encode I-type instruction word. -/
def encodeI (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    BitVec 32 :=
  imm ++ (regBits rs1 ++ (f3 ++ (regBits rd ++ op)))

/-- Encode RV64 6-bit immediate shift instruction word (`SLLI`/`SRLI`/`SRAI`). -/
def encodeIShift (f6 : BitVec 6) (shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg)
    (op : BitVec 7) : BitVec 32 :=
  f6 ++ (shamt ++ (regBits rs1 ++ (f3 ++ (regBits rd ++ op))))

/-- Encode S-type store instruction word (`SB`/`SH`/`SW`/`SD`). -/
def encodeS (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ (regBits rs2 ++ (regBits rs1 ++ (f3 ++ (imm.extractLsb' 0 5 ++ op))))

/-- Encode B-type conditional branch instruction word (`BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`). -/
def encodeB (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) : BitVec 32 :=
  off.extractLsb' 12 1 ++ (off.extractLsb' 5 6 ++
    (regBits rs2 ++ (regBits rs1 ++ (f3 ++ (off.extractLsb' 1 4 ++
      (off.extractLsb' 11 1 ++ op))))))

/-- Encode U-type upper-immediate instruction word (`LUI`/`AUIPC`). -/
def encodeU (imm : BitVec 20) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ (regBits rd ++ op)

/-- Encode J-type jump instruction word (`JAL`). -/
def encodeJ (off : BitVec 21) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  off.extractLsb' 20 1 ++ (off.extractLsb' 1 10 ++
    (off.extractLsb' 11 1 ++ (off.extractLsb' 12 8 ++ (regBits rd ++ op))))

-- Field extraction lemmas for each format (instant, algebraic, zero brute-force)

private theorem encodeR_op (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeR f7 rs2 rs1 f3 rd op).extractLsb' 0 7 = op := by
  unfold encodeR
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]

private theorem encodeR_rd (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeR f7 rs2 rs1 f3 rd op).extractLsb' 7 5 = regBits rd := by
  unfold encodeR
  rw [extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_high _ _ 7 5 (by decide), extractLsb'_self]

private theorem encodeR_f3 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeR f7 rs2 rs1 f3 rd op).extractLsb' 12 3 = f3 := by
  unfold encodeR
  rw [extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_low _ _ 12 3 (by decide),
      extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_high _ _ 12 3 (by decide),
      extractLsb'_self]

private theorem encodeR_rs1 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeR f7 rs2 rs1 f3 rd op).extractLsb' 15 5 = regBits rs1 := by
  unfold encodeR
  rw [extractLsb'_append_low _ _ 15 5 (by decide), extractLsb'_append_low _ _ 15 5 (by decide),
      extractLsb'_append_high _ _ 15 5 (by decide), extractLsb'_self]

private theorem encodeR_rs2 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeR f7 rs2 rs1 f3 rd op).extractLsb' 20 5 = regBits rs2 := by
  unfold encodeR
  rw [extractLsb'_append_low _ _ 20 5 (by decide), extractLsb'_append_high _ _ 20 5 (by decide),
      extractLsb'_self]

private theorem encodeR_f7 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeR f7 rs2 rs1 f3 rd op).extractLsb' 25 7 = f7 := by
  unfold encodeR
  rw [extractLsb'_append_high _ _ 25 7 (by decide), extractLsb'_self]

private theorem encodeI_op (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeI imm rs1 f3 rd op).extractLsb' 0 7 = op := by
  unfold encodeI
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_self]

private theorem encodeI_rd (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeI imm rs1 f3 rd op).extractLsb' 7 5 = regBits rd := by
  unfold encodeI
  rw [extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_self]

private theorem encodeI_f3 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeI imm rs1 f3 rd op).extractLsb' 12 3 = f3 := by
  unfold encodeI
  rw [extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_low _ _ 12 3 (by decide),
      extractLsb'_append_high _ _ 12 3 (by decide), extractLsb'_self]

private theorem encodeI_rs1 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeI imm rs1 f3 rd op).extractLsb' 15 5 = regBits rs1 := by
  unfold encodeI
  rw [extractLsb'_append_low _ _ 15 5 (by decide), extractLsb'_append_high _ _ 15 5 (by decide),
      extractLsb'_self]

private theorem encodeI_imm (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    immI (encodeI imm rs1 f3 rd op) = imm := by
  unfold immI encodeI
  rw [extractLsb'_append_high _ _ 20 12 (by decide), extractLsb'_self]

private theorem encodeIShift_op (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeIShift f6 shamt rs1 f3 rd op).extractLsb' 0 7 = op := by
  unfold encodeIShift
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]

private theorem encodeIShift_rd (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeIShift f6 shamt rs1 f3 rd op).extractLsb' 7 5 = regBits rd := by
  unfold encodeIShift
  rw [extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_high _ _ 7 5 (by decide), extractLsb'_self]

private theorem encodeIShift_f3 (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeIShift f6 shamt rs1 f3 rd op).extractLsb' 12 3 = f3 := by
  unfold encodeIShift
  rw [extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_low _ _ 12 3 (by decide),
      extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_high _ _ 12 3 (by decide),
      extractLsb'_self]

private theorem encodeIShift_rs1 (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeIShift f6 shamt rs1 f3 rd op).extractLsb' 15 5 = regBits rs1 := by
  unfold encodeIShift
  rw [extractLsb'_append_low _ _ 15 5 (by decide), extractLsb'_append_low _ _ 15 5 (by decide),
      extractLsb'_append_high _ _ 15 5 (by decide), extractLsb'_self]

private theorem encodeIShift_shamt (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeIShift f6 shamt rs1 f3 rd op).extractLsb' 20 6 = shamt := by
  unfold encodeIShift
  rw [extractLsb'_append_low _ _ 20 6 (by decide), extractLsb'_append_high _ _ 20 6 (by decide),
      extractLsb'_self]

private theorem encodeIShift_f6 (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encodeIShift f6 shamt rs1 f3 rd op).extractLsb' 26 6 = f6 := by
  unfold encodeIShift
  rw [extractLsb'_append_high _ _ 26 6 (by decide), extractLsb'_self]

private theorem encodeS_op (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeS imm rs2 rs1 f3 op).extractLsb' 0 7 = op := by
  unfold encodeS
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]

private theorem encodeS_f3 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeS imm rs2 rs1 f3 op).extractLsb' 12 3 = f3 := by
  unfold encodeS
  rw [extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_low _ _ 12 3 (by decide),
      extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_high _ _ 12 3 (by decide),
      extractLsb'_self]

private theorem encodeS_rs1 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeS imm rs2 rs1 f3 op).extractLsb' 15 5 = regBits rs1 := by
  unfold encodeS
  rw [extractLsb'_append_low _ _ 15 5 (by decide), extractLsb'_append_low _ _ 15 5 (by decide),
      extractLsb'_append_high _ _ 15 5 (by decide), extractLsb'_self]

private theorem encodeS_rs2 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeS imm rs2 rs1 f3 op).extractLsb' 20 5 = regBits rs2 := by
  unfold encodeS
  rw [extractLsb'_append_low _ _ 20 5 (by decide), extractLsb'_append_high _ _ 20 5 (by decide),
      extractLsb'_self]

private theorem encodeS_imm (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    immS (encodeS imm rs2 rs1 f3 op) = imm := by
  unfold immS encodeS
  rw [extractLsb'_append_high _ _ 25 7 (by decide), extractLsb'_self,
      extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_high _ _ 7 5 (by decide), extractLsb'_self]
  exact (extractLsb'_append_adjacent imm 0 5 7).trans (extractLsb'_self imm)

private theorem encodeB_op (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeB off rs2 rs1 f3 op).extractLsb' 0 7 = op := by
  unfold encodeB
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]

private theorem encodeB_f3 (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeB off rs2 rs1 f3 op).extractLsb' 12 3 = f3 := by
  unfold encodeB
  rw [extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_low _ _ 12 3 (by decide),
      extractLsb'_append_low _ _ 12 3 (by decide), extractLsb'_append_low _ _ 12 3 (by decide),
      extractLsb'_append_high _ _ 12 3 (by decide), extractLsb'_self]

private theorem encodeB_rs1 (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeB off rs2 rs1 f3 op).extractLsb' 15 5 = regBits rs1 := by
  unfold encodeB
  rw [extractLsb'_append_low _ _ 15 5 (by decide), extractLsb'_append_low _ _ 15 5 (by decide),
      extractLsb'_append_low _ _ 15 5 (by decide), extractLsb'_append_high _ _ 15 5 (by decide),
      extractLsb'_self]

private theorem encodeB_rs2 (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encodeB off rs2 rs1 f3 op).extractLsb' 20 5 = regBits rs2 := by
  unfold encodeB
  rw [extractLsb'_append_low _ _ 20 5 (by decide), extractLsb'_append_low _ _ 20 5 (by decide),
      extractLsb'_append_high _ _ 20 5 (by decide), extractLsb'_self]

private theorem encodeB_imm (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7)
    (heven : off.getLsbD 0 = false) :
    immB (encodeB off rs2 rs1 f3 op) = off := by
  have h31 : (encodeB off rs2 rs1 f3 op).extractLsb' 31 1 = off.extractLsb' 12 1 := by
    unfold encodeB
    rw [extractLsb'_append_high _ _ 31 1 (by decide), extractLsb'_self]
  have h7 : (encodeB off rs2 rs1 f3 op).extractLsb' 7 1 = off.extractLsb' 11 1 := by
    unfold encodeB
    rw [extractLsb'_append_low _ _ 7 1 (by decide), extractLsb'_append_low _ _ 7 1 (by decide),
        extractLsb'_append_low _ _ 7 1 (by decide), extractLsb'_append_low _ _ 7 1 (by decide),
        extractLsb'_append_low _ _ 7 1 (by decide), extractLsb'_append_low _ _ 7 1 (by decide),
        extractLsb'_append_high _ _ 7 1 (by decide), extractLsb'_self]
  have h25 : (encodeB off rs2 rs1 f3 op).extractLsb' 25 6 = off.extractLsb' 5 6 := by
    unfold encodeB
    rw [extractLsb'_append_low _ _ 25 6 (by decide), extractLsb'_append_high _ _ 25 6 (by decide),
        extractLsb'_self]
  have h8 : (encodeB off rs2 rs1 f3 op).extractLsb' 8 4 = off.extractLsb' 1 4 := by
    unfold encodeB
    rw [extractLsb'_append_low _ _ 8 4 (by decide), extractLsb'_append_low _ _ 8 4 (by decide),
        extractLsb'_append_low _ _ 8 4 (by decide), extractLsb'_append_low _ _ 8 4 (by decide),
        extractLsb'_append_low _ _ 8 4 (by decide), extractLsb'_append_high _ _ 8 4 (by decide),
        extractLsb'_self]
  unfold immB
  rw [h31, h7, h25, h8, ← extractLsb'_bit0_zero off heven]
  have h1 : off.extractLsb' 12 1 ++ off.extractLsb' 11 1 = off.extractLsb' 11 2 :=
    extractLsb'_append_adjacent off 11 1 1
  have h2 : off.extractLsb' 11 2 ++ off.extractLsb' 5 6 = off.extractLsb' 5 8 :=
    extractLsb'_append_adjacent off 5 6 2
  have h3 : off.extractLsb' 5 8 ++ off.extractLsb' 1 4 = off.extractLsb' 1 12 :=
    extractLsb'_append_adjacent off 1 4 8
  have h4 : off.extractLsb' 1 12 ++ off.extractLsb' 0 1 = off.extractLsb' 0 13 :=
    extractLsb'_append_adjacent off 0 1 12
  rw [h1, h2, h3, h4, extractLsb'_self]

private theorem encodeU_op (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encodeU imm rd op).extractLsb' 0 7 = op := by
  unfold encodeU
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_self]

private theorem encodeU_rd (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encodeU imm rd op).extractLsb' 7 5 = regBits rd := by
  unfold encodeU
  rw [extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_self]

private theorem encodeU_imm (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    immU (encodeU imm rd op) = imm := by
  unfold immU encodeU
  rw [extractLsb'_append_high _ _ 12 20 (by decide), extractLsb'_self]

private theorem encodeJ_op (off : BitVec 21) (rd : Reg) (op : BitVec 7) :
    (encodeJ off rd op).extractLsb' 0 7 = op := by
  unfold encodeJ
  rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_append_low _ _ 0 7 (by decide),
      extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]

private theorem encodeJ_rd (off : BitVec 21) (rd : Reg) (op : BitVec 7) :
    (encodeJ off rd op).extractLsb' 7 5 = regBits rd := by
  unfold encodeJ
  rw [extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 7 5 (by decide), extractLsb'_append_low _ _ 7 5 (by decide),
      extractLsb'_append_high _ _ 7 5 (by decide), extractLsb'_self]

private theorem encodeJ_imm (off : BitVec 21) (rd : Reg) (op : BitVec 7)
    (heven : off.getLsbD 0 = false) :
    immJ (encodeJ off rd op) = off := by
  have h31 : (encodeJ off rd op).extractLsb' 31 1 = off.extractLsb' 20 1 := by
    unfold encodeJ
    rw [extractLsb'_append_high _ _ 31 1 (by decide), extractLsb'_self]
  have h12 : (encodeJ off rd op).extractLsb' 12 8 = off.extractLsb' 12 8 := by
    unfold encodeJ
    rw [extractLsb'_append_low _ _ 12 8 (by decide), extractLsb'_append_low _ _ 12 8 (by decide),
        extractLsb'_append_low _ _ 12 8 (by decide), extractLsb'_append_high _ _ 12 8 (by decide),
        extractLsb'_self]
  have h20 : (encodeJ off rd op).extractLsb' 20 1 = off.extractLsb' 11 1 := by
    unfold encodeJ
    rw [extractLsb'_append_low _ _ 20 1 (by decide), extractLsb'_append_low _ _ 20 1 (by decide),
        extractLsb'_append_high _ _ 20 1 (by decide), extractLsb'_self]
  have h21 : (encodeJ off rd op).extractLsb' 21 10 = off.extractLsb' 1 10 := by
    unfold encodeJ
    rw [extractLsb'_append_low _ _ 21 10 (by decide), extractLsb'_append_high _ _ 21 10 (by decide),
        extractLsb'_self]
  unfold immJ
  rw [h31, h12, h20, h21, ← extractLsb'_bit0_zero off heven]
  have h1 : off.extractLsb' 20 1 ++ off.extractLsb' 12 8 = off.extractLsb' 12 9 :=
    extractLsb'_append_adjacent off 12 8 1
  have h2 : off.extractLsb' 12 9 ++ off.extractLsb' 11 1 = off.extractLsb' 11 10 :=
    extractLsb'_append_adjacent off 11 1 9
  have h3 : off.extractLsb' 11 10 ++ off.extractLsb' 1 10 = off.extractLsb' 1 20 :=
    extractLsb'_append_adjacent off 1 10 10
  have h4 : off.extractLsb' 1 20 ++ off.extractLsb' 0 1 = off.extractLsb' 0 21 :=
    extractLsb'_append_adjacent off 0 1 20
  rw [h1, h2, h3, h4, extractLsb'_self]

/-- Fallible RV64IM instruction encoder. Returns `none` for unencodable pseudo-instructions
or odd branch/jump immediates. Covers all RV64I + RV64M base instructions needed by compressors. -/
def encodeInstr? : Instruction → Option (BitVec 32)
  -- R-type RV64I (opcode 0x33)
  | .base (.ADD rd rs1 rs2)  => some (encodeR 0x00#7 rs2 rs1 0#3 rd 0x33#7)
  | .base (.SUB rd rs1 rs2)  => some (encodeR 0x20#7 rs2 rs1 0#3 rd 0x33#7)
  | .base (.SLL rd rs1 rs2)  => some (encodeR 0x00#7 rs2 rs1 1#3 rd 0x33#7)
  | .base (.SLT rd rs1 rs2)  => some (encodeR 0x00#7 rs2 rs1 2#3 rd 0x33#7)
  | .base (.SLTU rd rs1 rs2) => some (encodeR 0x00#7 rs2 rs1 3#3 rd 0x33#7)
  | .base (.XOR rd rs1 rs2)  => some (encodeR 0x00#7 rs2 rs1 4#3 rd 0x33#7)
  | .base (.SRL rd rs1 rs2)  => some (encodeR 0x00#7 rs2 rs1 5#3 rd 0x33#7)
  | .base (.SRA rd rs1 rs2)  => some (encodeR 0x20#7 rs2 rs1 5#3 rd 0x33#7)
  | .base (.OR rd rs1 rs2)   => some (encodeR 0x00#7 rs2 rs1 6#3 rd 0x33#7)
  | .base (.AND rd rs1 rs2)  => some (encodeR 0x00#7 rs2 rs1 7#3 rd 0x33#7)
  -- R-type RV64M (opcode 0x33, funct7 = 0x01)
  | .base (.MUL rd rs1 rs2)    => some (encodeR 0x01#7 rs2 rs1 0#3 rd 0x33#7)
  | .base (.MULH rd rs1 rs2)   => some (encodeR 0x01#7 rs2 rs1 1#3 rd 0x33#7)
  | .base (.MULHSU rd rs1 rs2) => some (encodeR 0x01#7 rs2 rs1 2#3 rd 0x33#7)
  | .base (.MULHU rd rs1 rs2)  => some (encodeR 0x01#7 rs2 rs1 3#3 rd 0x33#7)
  | .base (.DIV rd rs1 rs2)    => some (encodeR 0x01#7 rs2 rs1 4#3 rd 0x33#7)
  | .base (.DIVU rd rs1 rs2)   => some (encodeR 0x01#7 rs2 rs1 5#3 rd 0x33#7)
  | .base (.REM rd rs1 rs2)    => some (encodeR 0x01#7 rs2 rs1 6#3 rd 0x33#7)
  | .base (.REMU rd rs1 rs2)   => some (encodeR 0x01#7 rs2 rs1 7#3 rd 0x33#7)
  -- I-type RV64I ALU & shifts (opcode 0x13)
  | .base (.ADDI rd rs1 imm)   => some (encodeI imm rs1 0#3 rd 0x13#7)
  | .base (.SLTI rd rs1 imm)   => some (encodeI imm rs1 2#3 rd 0x13#7)
  | .base (.SLTIU rd rs1 imm)  => some (encodeI imm rs1 3#3 rd 0x13#7)
  | .base (.XORI rd rs1 imm)   => some (encodeI imm rs1 4#3 rd 0x13#7)
  | .base (.ORI rd rs1 imm)    => some (encodeI imm rs1 6#3 rd 0x13#7)
  | .base (.ANDI rd rs1 imm)   => some (encodeI imm rs1 7#3 rd 0x13#7)
  | .base (.SLLI rd rs1 shamt) => some (encodeIShift 0x00#6 shamt rs1 1#3 rd 0x13#7)
  | .base (.SRLI rd rs1 shamt) => some (encodeIShift 0x00#6 shamt rs1 5#3 rd 0x13#7)
  | .base (.SRAI rd rs1 shamt) => some (encodeIShift 0x10#6 shamt rs1 5#3 rd 0x13#7)
  -- U-type (opcodes 0x37, 0x17)
  | .base (.LUI rd imm)   => some (encodeU imm rd 0x37#7)
  | .base (.AUIPC rd imm) => some (encodeU imm rd 0x17#7)
  -- Loads (opcode 0x03)
  | .base (.LB rd rs1 off)  => some (encodeI off rs1 0#3 rd 0x03#7)
  | .base (.LH rd rs1 off)  => some (encodeI off rs1 1#3 rd 0x03#7)
  | .base (.LW rd rs1 off)  => some (encodeI off rs1 2#3 rd 0x03#7)
  | .base (.LD rd rs1 off)  => some (encodeI off rs1 3#3 rd 0x03#7)
  | .base (.LBU rd rs1 off) => some (encodeI off rs1 4#3 rd 0x03#7)
  | .base (.LHU rd rs1 off) => some (encodeI off rs1 5#3 rd 0x03#7)
  | .base (.LWU rd rs1 off) => some (encodeI off rs1 6#3 rd 0x03#7)
  -- Stores (opcode 0x23)
  | .base (.SB rs1 rs2 off) => some (encodeS off rs2 rs1 0#3 0x23#7)
  | .base (.SH rs1 rs2 off) => some (encodeS off rs2 rs1 1#3 0x23#7)
  | .base (.SW rs1 rs2 off) => some (encodeS off rs2 rs1 2#3 0x23#7)
  | .base (.SD rs1 rs2 off) => some (encodeS off rs2 rs1 3#3 0x23#7)
  -- Branches (opcode 0x63, require even 13-bit signed byte offset)
  | .base (.BEQ rs1 rs2 off)  => if off.getLsbD 0 then none else some (encodeB off rs2 rs1 0#3 0x63#7)
  | .base (.BNE rs1 rs2 off)  => if off.getLsbD 0 then none else some (encodeB off rs2 rs1 1#3 0x63#7)
  | .base (.BLT rs1 rs2 off)  => if off.getLsbD 0 then none else some (encodeB off rs2 rs1 4#3 0x63#7)
  | .base (.BGE rs1 rs2 off)  => if off.getLsbD 0 then none else some (encodeB off rs2 rs1 5#3 0x63#7)
  | .base (.BLTU rs1 rs2 off) => if off.getLsbD 0 then none else some (encodeB off rs2 rs1 6#3 0x63#7)
  | .base (.BGEU rs1 rs2 off) => if off.getLsbD 0 then none else some (encodeB off rs2 rs1 7#3 0x63#7)
  -- Jumps (opcodes 0x6f, 0x67)
  | .base (.JAL rd off)      => if off.getLsbD 0 then none else some (encodeJ off rd 0x6f#7)
  | .base (.JALR rd rs1 off) => some (encodeI off rs1 0#3 rd 0x67#7)
  -- System (opcode 0x73)
  | .base .ECALL  => some 0x00000073#32
  | .base .EBREAK => some 0x00100073#32
  | _ => none

/-- Total encoder defaulting unencodable instructions to `0#32`. Pair with `isEncodable`. -/
def encodeInstr (instr : Instruction) : BitVec 32 :=
  (encodeInstr? instr).getD 0#32

/-- Decidable check that `instr` is supported by `encodeInstr?`. -/
def isEncodable (instr : Instruction) : Bool :=
  (encodeInstr? instr).isSome

/-- Encode a full list of instructions to 32-bit machine words. -/
def encodeProgram (instrs : List Instruction) : List (BitVec 32) :=
  instrs.map encodeInstr

/-- Fallible assembler returning `some words` iff every instruction is encodable. -/
def assemble? (instrs : List Instruction) : Option (List (BitVec 32)) :=
  instrs.mapM encodeInstr?

-- Helper lemmas dispatching `decodeInstruction` on each format

private theorem decode_encodeR_op33 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg)
    (hf : (f7.toNat = 0x00 ∧ f3.toNat ≤ 7) ∨
          (f7.toNat = 0x20 ∧ (f3.toNat = 0 ∨ f3.toNat = 5)) ∨
          (f7.toNat = 0x01 ∧ f3.toNat ≤ 7)) :
    decodeInstruction (encodeR f7 rs2 rs1 f3 rd 0x33#7) =
      Option.map Instruction.base
        (match f7.toNat, f3.toNat with
        | 0x00, 0 => some (.ADD rd rs1 rs2)
        | 0x20, 0 => some (.SUB rd rs1 rs2)
        | 0x00, 1 => some (.SLL rd rs1 rs2)
        | 0x00, 2 => some (.SLT rd rs1 rs2)
        | 0x00, 3 => some (.SLTU rd rs1 rs2)
        | 0x00, 4 => some (.XOR rd rs1 rs2)
        | 0x00, 5 => some (.SRL rd rs1 rs2)
        | 0x20, 5 => some (.SRA rd rs1 rs2)
        | 0x00, 6 => some (.OR rd rs1 rs2)
        | 0x00, 7 => some (.AND rd rs1 rs2)
        | 0x01, 0 => some (.MUL rd rs1 rs2)
        | 0x01, 1 => some (.MULH rd rs1 rs2)
        | 0x01, 2 => some (.MULHSU rd rs1 rs2)
        | 0x01, 3 => some (.MULHU rd rs1 rs2)
        | 0x01, 4 => some (.DIV rd rs1 rs2)
        | 0x01, 5 => some (.DIVU rd rs1 rs2)
        | 0x01, 6 => some (.REM rd rs1 rs2)
        | 0x01, 7 => some (.REMU rd rs1 rs2)
        | _, _ => none) := by
  unfold decodeInstruction decode
  rw [encodeR_op, encodeR_rd, encodeR_f3, encodeR_rs1, encodeR_rs2, encodeR_f7,
      regOfBits_regBits, regOfBits_regBits, regOfBits_regBits]
  simp only [show (0x33#7).toNat = 0x33 from rfl, show (0x33 = 0x73) ↔ False by decide,
    show (0x33 = 0x3b) ↔ False by decide, show (0x33 = 0x1b) ↔ False by decide,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  rcases hf with ⟨h7, h3⟩ | ⟨h7, h3 | h3⟩ | ⟨h7, h3⟩
  · have hc : f3.toNat = 0 ∨ f3.toNat = 1 ∨ f3.toNat = 2 ∨ f3.toNat = 3 ∨
        f3.toNat = 4 ∨ f3.toNat = 5 ∨ f3.toNat = 6 ∨ f3.toNat = 7 := by omega
    rcases hc with h | h | h | h | h | h | h | h <;> rw [h7, h] <;> rfl
  · rw [h7, h3]; rfl
  · rw [h7, h3]; rfl
  · have hc : f3.toNat = 0 ∨ f3.toNat = 1 ∨ f3.toNat = 2 ∨ f3.toNat = 3 ∨
        f3.toNat = 4 ∨ f3.toNat = 5 ∨ f3.toNat = 6 ∨ f3.toNat = 7 := by omega
    rcases hc with h | h | h | h | h | h | h | h <;> rw [h7, h] <;> rfl

private theorem decode_encodeI_op13 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg)
    (hf3 : f3.toNat = 0 ∨ f3.toNat = 2 ∨ f3.toNat = 3 ∨ f3.toNat = 4 ∨ f3.toNat = 6 ∨ f3.toNat = 7) :
    decodeInstruction (encodeI imm rs1 f3 rd 0x13#7) =
      (match f3.toNat with
      | 0 => some (.base (.ADDI rd rs1 imm))
      | 2 => some (.base (.SLTI rd rs1 imm))
      | 3 => some (.base (.SLTIU rd rs1 imm))
      | 4 => some (.base (.XORI rd rs1 imm))
      | 6 => some (.base (.ORI rd rs1 imm))
      | 7 => some (.base (.ANDI rd rs1 imm))
      | _ => none) := by
  unfold decodeInstruction decode
  rw [encodeI_op, encodeI_rd, encodeI_f3, encodeI_rs1, encodeI_imm,
      regOfBits_regBits, regOfBits_regBits]
  simp only [show (0x13#7).toNat = 0x13 from rfl, show (0x13 = 0x73) ↔ False by decide,
    show (0x13 = 0x3b) ↔ False by decide, show (0x13 = 0x1b) ↔ False by decide,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  rcases hf3 with h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem decode_encodeIShift_op13 (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg)
    (h : (f3.toNat = 1 ∧ f6.toNat = 0x00) ∨ (f3.toNat = 5 ∧ (f6.toNat = 0x00 ∨ f6.toNat = 0x10))) :
    decodeInstruction (encodeIShift f6 shamt rs1 f3 rd 0x13#7) =
      (if f3.toNat = 1 then some (.base (.SLLI rd rs1 shamt))
       else if f6.toNat = 0x00 then some (.base (.SRLI rd rs1 shamt))
       else some (.base (.SRAI rd rs1 shamt))) := by
  unfold decodeInstruction decode
  rw [encodeIShift_op, encodeIShift_rd, encodeIShift_f3, encodeIShift_rs1,
      encodeIShift_shamt, encodeIShift_f6, regOfBits_regBits, regOfBits_regBits]
  simp only [show (0x13#7).toNat = 0x13 from rfl, show (0x13 = 0x73) ↔ False by decide,
    show (0x13 = 0x3b) ↔ False by decide, show (0x13 = 0x1b) ↔ False by decide,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  rcases h with ⟨h3, h6⟩ | ⟨h3, h6 | h6⟩
  · rw [h3, h6]; rfl
  · rw [h3, h6]; rfl
  · rw [h3, h6]; rfl

private theorem decode_encodeI_load (off : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg)
    (hf3 : f3.toNat ≤ 6) :
    decodeInstruction (encodeI off rs1 f3 rd 0x03#7) =
      (match f3.toNat with
      | 0 => some (.base (.LB rd rs1 off))
      | 1 => some (.base (.LH rd rs1 off))
      | 2 => some (.base (.LW rd rs1 off))
      | 3 => some (.base (.LD rd rs1 off))
      | 4 => some (.base (.LBU rd rs1 off))
      | 5 => some (.base (.LHU rd rs1 off))
      | 6 => some (.base (.LWU rd rs1 off))
      | _ => none) := by
  unfold decodeInstruction decode
  rw [encodeI_op, encodeI_rd, encodeI_f3, encodeI_rs1, encodeI_imm,
      regOfBits_regBits, regOfBits_regBits]
  simp only [show (0x03#7).toNat = 0x03 from rfl, show (0x03 = 0x73) ↔ False by decide,
    show (0x03 = 0x3b) ↔ False by decide, show (0x03 = 0x1b) ↔ False by decide,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  have hcases : f3.toNat = 0 ∨ f3.toNat = 1 ∨ f3.toNat = 2 ∨ f3.toNat = 3 ∨
      f3.toNat = 4 ∨ f3.toNat = 5 ∨ f3.toNat = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem decode_encodeS_store (off : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3)
    (hf3 : f3.toNat ≤ 3) :
    decodeInstruction (encodeS off rs2 rs1 f3 0x23#7) =
      (match f3.toNat with
      | 0 => some (.base (.SB rs1 rs2 off))
      | 1 => some (.base (.SH rs1 rs2 off))
      | 2 => some (.base (.SW rs1 rs2 off))
      | 3 => some (.base (.SD rs1 rs2 off))
      | _ => none) := by
  unfold decodeInstruction decode
  rw [encodeS_op, encodeS_f3, encodeS_rs1, encodeS_rs2, encodeS_imm,
      regOfBits_regBits, regOfBits_regBits]
  simp only [show (0x23#7).toNat = 0x23 from rfl, show (0x23 = 0x73) ↔ False by decide,
    show (0x23 = 0x3b) ↔ False by decide, show (0x23 = 0x1b) ↔ False by decide,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  have hcases : f3.toNat = 0 ∨ f3.toNat = 1 ∨ f3.toNat = 2 ∨ f3.toNat = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] <;> rfl

private theorem decode_encodeB_branch (off : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3)
    (heven : off.getLsbD 0 = false)
    (hf3 : f3.toNat = 0 ∨ f3.toNat = 1 ∨ f3.toNat = 4 ∨ f3.toNat = 5 ∨ f3.toNat = 6 ∨ f3.toNat = 7) :
    decodeInstruction (encodeB off rs2 rs1 f3 0x63#7) =
      (match f3.toNat with
      | 0 => some (.base (.BEQ rs1 rs2 off))
      | 1 => some (.base (.BNE rs1 rs2 off))
      | 4 => some (.base (.BLT rs1 rs2 off))
      | 5 => some (.base (.BGE rs1 rs2 off))
      | 6 => some (.base (.BLTU rs1 rs2 off))
      | 7 => some (.base (.BGEU rs1 rs2 off))
      | _ => none) := by
  unfold decodeInstruction decode
  rw [encodeB_op, encodeB_f3, encodeB_rs1, encodeB_rs2, encodeB_imm off rs2 rs1 f3 0x63#7 heven,
      regOfBits_regBits, regOfBits_regBits]
  simp only [show (0x63#7).toNat = 0x63 from rfl, show (0x63 = 0x73) ↔ False by decide,
    show (0x63 = 0x3b) ↔ False by decide, show (0x63 = 0x1b) ↔ False by decide,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  rcases hf3 with h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem decode_encodeU_lui (imm : BitVec 20) (rd : Reg) :
    decodeInstruction (encodeU imm rd 0x37#7) = some (.base (.LUI rd imm)) := by
  unfold decodeInstruction decode
  rw [encodeU_op, encodeU_rd, encodeU_imm, regOfBits_regBits]
  rfl

private theorem decode_encodeU_auipc (imm : BitVec 20) (rd : Reg) :
    decodeInstruction (encodeU imm rd 0x17#7) = some (.base (.AUIPC rd imm)) := by
  unfold decodeInstruction decode
  rw [encodeU_op, encodeU_rd, encodeU_imm, regOfBits_regBits]
  rfl

private theorem decode_encodeJ_jal (off : BitVec 21) (rd : Reg) (heven : off.getLsbD 0 = false) :
    decodeInstruction (encodeJ off rd 0x6f#7) = some (.base (.JAL rd off)) := by
  unfold decodeInstruction decode
  rw [encodeJ_op, encodeJ_rd, encodeJ_imm off rd 0x6f#7 heven, regOfBits_regBits]
  rfl

private theorem decode_encodeI_jalr (off : BitVec 12) (rs1 rd : Reg) :
    decodeInstruction (encodeI off rs1 0#3 rd 0x67#7) = some (.base (.JALR rd rs1 off)) := by
  unfold decodeInstruction decode
  rw [encodeI_op, encodeI_rd, encodeI_f3, encodeI_rs1, encodeI_imm,
      regOfBits_regBits, regOfBits_regBits]
  rfl

/-- Master round-trip soundness theorem: any word produced by `encodeInstr?` decodes
back to the exact original `Riscv.Instruction`. -/
theorem decode_encodeInstr? {instr : Instruction} {w : BitVec 32}
    (h : encodeInstr? instr = some w) :
    decodeInstruction w = some instr := by
  cases instr with
  | word _ _ _ _ => cases h
  | sraiw _ _ _ => cases h
  | base i =>
    cases i with
    | ADD rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 0#3 rd (Or.inl ⟨rfl, by decide⟩)
    | SUB rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x20#7 rs2 rs1 0#3 rd (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    | SLL rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 1#3 rd (Or.inl ⟨rfl, by decide⟩)
    | SLT rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 2#3 rd (Or.inl ⟨rfl, by decide⟩)
    | SLTU rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 3#3 rd (Or.inl ⟨rfl, by decide⟩)
    | XOR rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 4#3 rd (Or.inl ⟨rfl, by decide⟩)
    | SRL rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 5#3 rd (Or.inl ⟨rfl, by decide⟩)
    | SRA rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x20#7 rs2 rs1 5#3 rd (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    | OR rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 6#3 rd (Or.inl ⟨rfl, by decide⟩)
    | AND rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x00#7 rs2 rs1 7#3 rd (Or.inl ⟨rfl, by decide⟩)
    | MUL rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 0#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | MULH rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 1#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | MULHSU rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 2#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | MULHU rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 3#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | DIV rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 4#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | DIVU rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 5#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | REM rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 6#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | REMU rd rs1 rs2 => cases h; exact decode_encodeR_op33 0x01#7 rs2 rs1 7#3 rd (Or.inr (Or.inr ⟨rfl, by decide⟩))
    | ADDI rd rs1 imm => cases h; exact decode_encodeI_op13 imm rs1 0#3 rd (Or.inl rfl)
    | SLTI rd rs1 imm => cases h; exact decode_encodeI_op13 imm rs1 2#3 rd (Or.inr (Or.inl rfl))
    | SLTIU rd rs1 imm => cases h; exact decode_encodeI_op13 imm rs1 3#3 rd (Or.inr (Or.inr (Or.inl rfl)))
    | XORI rd rs1 imm => cases h; exact decode_encodeI_op13 imm rs1 4#3 rd (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | ORI rd rs1 imm => cases h; exact decode_encodeI_op13 imm rs1 6#3 rd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | ANDI rd rs1 imm => cases h; exact decode_encodeI_op13 imm rs1 7#3 rd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    | SLLI rd rs1 shamt => cases h; exact decode_encodeIShift_op13 0x00#6 shamt rs1 1#3 rd (Or.inl ⟨rfl, rfl⟩)
    | SRLI rd rs1 shamt => cases h; exact decode_encodeIShift_op13 0x00#6 shamt rs1 5#3 rd (Or.inr ⟨rfl, Or.inl rfl⟩)
    | SRAI rd rs1 shamt => cases h; exact decode_encodeIShift_op13 0x10#6 shamt rs1 5#3 rd (Or.inr ⟨rfl, Or.inr rfl⟩)
    | LUI rd imm => cases h; exact decode_encodeU_lui imm rd
    | AUIPC rd imm => cases h; exact decode_encodeU_auipc imm rd
    | LB rd rs1 off => cases h; exact decode_encodeI_load off rs1 0#3 rd (by decide)
    | LH rd rs1 off => cases h; exact decode_encodeI_load off rs1 1#3 rd (by decide)
    | LW rd rs1 off => cases h; exact decode_encodeI_load off rs1 2#3 rd (by decide)
    | LD rd rs1 off => cases h; exact decode_encodeI_load off rs1 3#3 rd (by decide)
    | LBU rd rs1 off => cases h; exact decode_encodeI_load off rs1 4#3 rd (by decide)
    | LHU rd rs1 off => cases h; exact decode_encodeI_load off rs1 5#3 rd (by decide)
    | LWU rd rs1 off => cases h; exact decode_encodeI_load off rs1 6#3 rd (by decide)
    | SB rs1 rs2 off => cases h; exact decode_encodeS_store off rs2 rs1 0#3 (by decide)
    | SH rs1 rs2 off => cases h; exact decode_encodeS_store off rs2 rs1 1#3 (by decide)
    | SW rs1 rs2 off => cases h; exact decode_encodeS_store off rs2 rs1 2#3 (by decide)
    | SD rs1 rs2 off => cases h; exact decode_encodeS_store off rs2 rs1 3#3 (by decide)
    | BEQ rs1 rs2 off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeB_branch off rs2 rs1 0#3 hb (Or.inl rfl)
      · rw [hb] at h; cases h
    | BNE rs1 rs2 off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeB_branch off rs2 rs1 1#3 hb (Or.inr (Or.inl rfl))
      · rw [hb] at h; cases h
    | BLT rs1 rs2 off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeB_branch off rs2 rs1 4#3 hb (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hb] at h; cases h
    | BGE rs1 rs2 off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeB_branch off rs2 rs1 5#3 hb (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [hb] at h; cases h
    | BLTU rs1 rs2 off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeB_branch off rs2 rs1 6#3 hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · rw [hb] at h; cases h
    | BGEU rs1 rs2 off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeB_branch off rs2 rs1 7#3 hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · rw [hb] at h; cases h
    | JAL rd off =>
      dsimp only [encodeInstr?] at h
      cases hb : off.getLsbD 0
      · rw [hb] at h; cases h; exact decode_encodeJ_jal off rd hb
      · rw [hb] at h; cases h
    | JALR rd rs1 off => cases h; exact decode_encodeI_jalr off rs1 rd
    | ECALL => cases h; rfl
    | EBREAK => cases h; rfl
    | MV _ _ | LI _ _ | NOP | ADDIW _ _ _ | ADDW _ _ _ | SUBW _ _ _
    | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _ | SLLIW _ _ _ | SRLIW _ _ _ | SRAIW _ _ _
    | CSRS _ _ | FENCE | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
      cases h

/-- Total encoder soundness when `isEncodable instr = true`. -/
theorem decode_encodeInstr {instr : Instruction} (h : isEncodable instr = true) :
    decodeInstruction (encodeInstr instr) = some instr := by
  unfold isEncodable at h
  unfold encodeInstr
  cases he : encodeInstr? instr with
  | none => rw [he] at h; cases h
  | some w => exact decode_encodeInstr? he

-- =====================================================================
-- Section 4: Automatic SliceAt Discharge for Assembled Programs
-- =====================================================================

/-- Discharge `SliceAt` for an image whose `code` is `encodeProgram instrs` at base `0`. -/
theorem sliceAt_of_encodeProgram {data : List Byte} {instrs : List Instruction}
    (hbound : instrs.length ≤ 2 ^ 40)
    (henc : instrs.all isEncodable = true) :
    SliceAt { code := encodeProgram instrs, data := data } 0 instrs := by
  refine ⟨by rw [Nat.zero_add]; exact hbound, fun k hk => ?_⟩
  rw [Nat.zero_add, encodeProgram, List.getElem?_map, List.getElem?_eq_getElem hk]
  dsimp only [Option.map_some, Option.bind_some]
  have hall := List.all_eq_true.mp henc instrs[k] (List.getElem_mem hk)
  exact decode_encodeInstr hall

/-- Discharge `SliceAt` when `encodeProgram instrs` is embedded at offset `base` in `image.code`. -/
theorem sliceAt_of_code_slice {image : Image} {base : Nat} {instrs : List Instruction}
    (hbound : base + instrs.length ≤ 2 ^ 40)
    (henc : instrs.all isEncodable = true)
    (hmatch : ∀ k, (hk : k < instrs.length) →
      image.code[base + k]? = some (encodeInstr instrs[k])) :
    SliceAt image base instrs := by
  refine ⟨hbound, fun k hk => ?_⟩
  rw [hmatch k hk]
  dsimp only [Option.bind_some]
  exact decode_encodeInstr (List.all_eq_true.mp henc instrs[k] (List.getElem_mem hk))

private theorem assemble?_length : ∀ {instrs : List Instruction} {words : List (BitVec 32)},
    assemble? instrs = some words → words.length = instrs.length := by
  intro instrs
  induction instrs with
  | nil => intro words hasm; cases hasm; rfl
  | cons x xs ih =>
    intro words hasm
    unfold assemble? at hasm
    simp only [List.mapM_cons, Bind.bind, Option.bind, Pure.pure] at hasm
    cases hx : encodeInstr? x with
    | none => rw [hx] at hasm; cases hasm
    | some wx =>
      rw [hx] at hasm
      cases hxs : xs.mapM encodeInstr? with
      | none => rw [hxs] at hasm; cases hasm
      | some wxs =>
        rw [hxs] at hasm; cases hasm
        simp only [List.length_cons, ih hxs]

private theorem assemble?_getElem : ∀ {instrs : List Instruction} {words : List (BitVec 32)}
    (hasm : assemble? instrs = some words) (k : Nat) (hk : k < instrs.length),
    ∃ w, encodeInstr? instrs[k] = some w ∧ words[k]'(assemble?_length hasm ▸ hk) = w := by
  intro instrs
  induction instrs with
  | nil => intro _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons x xs ih =>
    intro words hasm k hk
    unfold assemble? at hasm
    simp only [List.mapM_cons, Bind.bind, Option.bind, Pure.pure] at hasm
    cases hx : encodeInstr? x with
    | none => rw [hx] at hasm; cases hasm
    | some wx =>
      rw [hx] at hasm
      cases hxs : xs.mapM encodeInstr? with
      | none => rw [hxs] at hasm; cases hasm
      | some wxs =>
        rw [hxs] at hasm; cases hasm
        cases k with
        | zero => exact ⟨wx, hx, rfl⟩
        | succ k' => exact ih hxs k' (Nat.lt_of_succ_lt_succ hk)

/-- Discharge `SliceAt` from `assemble? instrs = some words`. -/
theorem sliceAt_of_assemble? {image : Image} {base : Nat} {instrs : List Instruction}
    {words : List (BitVec 32)}
    (hbound : base + instrs.length ≤ 2 ^ 40)
    (hasm : assemble? instrs = some words)
    (hmatch : ∀ k, (hk : k < words.length) → image.code[base + k]? = some words[k]) :
    SliceAt image base instrs := by
  have hlen := assemble?_length hasm
  refine ⟨hbound, fun k hk => ?_⟩
  obtain ⟨w, hw, hwk⟩ := assemble?_getElem hasm k hk
  rw [hmatch k (hlen ▸ hk), hwk]
  dsimp only [Option.bind_some]
  exact decode_encodeInstr? hw

-- =====================================================================
-- Section 5: Relocatable Branch/Jump Offset Builders
-- =====================================================================

/-- Signed 13-bit byte offset for branching from relative index `fromIdx` to `toIdx`. -/
def relBranchOff (fromIdx toIdx : Nat) : BitVec 13 :=
  BitVec.ofInt 13 (4 * ((toIdx : Int) - (fromIdx : Int)))

/-- Signed 21-bit byte offset for `JAL` from relative index `fromIdx` to `toIdx`. -/
def relJalOff (fromIdx toIdx : Nat) : BitVec 21 :=
  BitVec.ofInt 21 (4 * ((toIdx : Int) - (fromIdx : Int)))

theorem relBranchOff_even (fromIdx toIdx : Nat) :
    (relBranchOff fromIdx toIdx).getLsbD 0 = false := by
  unfold relBranchOff
  change (BitVec.ofInt 13 (4 * ((toIdx : Int) - (fromIdx : Int)))).toNat.testBit 0 = false
  rw [Nat.testBit_zero, BitVec.toNat_ofInt]
  exact decide_eq_false (by omega)

theorem relJalOff_even (fromIdx toIdx : Nat) :
    (relJalOff fromIdx toIdx).getLsbD 0 = false := by
  unfold relJalOff
  change (BitVec.ofInt 21 (4 * ((toIdx : Int) - (fromIdx : Int)))).toNat.testBit 0 = false
  rw [Nat.testBit_zero, BitVec.toNat_ofInt]
  exact decide_eq_false (by omega)

end Submission.Common
