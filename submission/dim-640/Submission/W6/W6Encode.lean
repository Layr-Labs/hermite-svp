import Submission.Bkz.BkzEncode

/-!
# Wave-6 RV64IM Instruction Encoder (`W6Encode`)

Clean, deterministic, zero-`VCVio` extension of `BkzEncode.encodeInstr` adding the extra
RV64IM instructions needed by the `FP128` `Dm-2HKZ` engine:
- U-type: `LUI`
- R-type: `SLL`, `SRL`, `SRA`, `SLT`, `MULH`, `MULHSU`, `MULHU`
- I-type: `SLTI`, `ORI`, `ANDI`, `SRAI`
- B-type: `BLT`, `BGE`, `BGEU`

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.W6.Encode

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP.Riscv
open HermiteSVP.Bkz.Encode

/-- U-type 32-bit encoding: `[31:12]=imm[31:12], [11:7]=rd, [6:0]=op`. -/
def encU (imm : BitVec 20) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ regBits rd ++ op

/-- Extended RV64IM instruction encoder for `W6Program`. -/
def w6EncodeInstr : Instr → BitVec 32
  | .LUI rd imm        => encU imm rd 0x37#7
  | .SLL rd rs1 rs2    => encR 0x00#7 rs2 rs1 1#3 rd 0x33#7
  | .SLT rd rs1 rs2    => encR 0x00#7 rs2 rs1 2#3 rd 0x33#7
  | .SRL rd rs1 rs2    => encR 0x00#7 rs2 rs1 5#3 rd 0x33#7
  | .SRA rd rs1 rs2    => encR 0x20#7 rs2 rs1 5#3 rd 0x33#7
  | .MULH rd rs1 rs2   => encR 0x01#7 rs2 rs1 1#3 rd 0x33#7
  | .MULHSU rd rs1 rs2 => encR 0x01#7 rs2 rs1 2#3 rd 0x33#7
  | .MULHU rd rs1 rs2  => encR 0x01#7 rs2 rs1 3#3 rd 0x33#7
  | .DIV rd rs1 rs2    => encR 0x01#7 rs2 rs1 4#3 rd 0x33#7
  | .REM rd rs1 rs2    => encR 0x01#7 rs2 rs1 6#3 rd 0x33#7
  | .SLTI rd rs1 imm   => encI imm rs1 2#3 rd 0x13#7
  | .ORI rd rs1 imm    => encI imm rs1 6#3 rd 0x13#7
  | .ANDI rd rs1 imm   => encI imm rs1 7#3 rd 0x13#7
  | .SRAI rd rs1 sh    => encShift 0x10#6 sh rs1 5#3 rd
  | .BLT rs1 rs2 off   => encB off rs2 rs1 4#3
  | .BGE rs1 rs2 off   => encB off rs2 rs1 5#3
  | .BGEU rs1 rs2 off  => encB off rs2 rs1 7#3
  | i                  => encodeInstr i

/-- Predicate characterizing instructions faithfully encoded by `w6EncodeInstr`. -/
def W6Encodable : Instr → Prop
  | .LUI ..    => True
  | .SLL ..    => True
  | .SLT ..    => True
  | .SRL ..    => True
  | .SRA ..    => True
  | .MULH ..   => True
  | .MULHSU .. => True
  | .MULHU ..  => True
  | .DIV ..    => True
  | .REM ..    => True
  | .SLTI ..   => True
  | .ORI ..    => True
  | .ANDI ..   => True
  | .SRAI ..   => True
  | .BLT _ _ off  => off.getLsbD 0 = false
  | .BGE _ _ off  => off.getLsbD 0 = false
  | .BGEU _ _ off => off.getLsbD 0 = false
  | i          => Encodable i

private theorem extractLsb'_append_low {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : start + len ≤ n) :
    (a ++ b).extractLsb' start len = b.extractLsb' start len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hlt : start + i < n := by omega
  simp [hlt]

private theorem extractLsb'_append_high {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : n ≤ start) :
    (a ++ b).extractLsb' start len = a.extractLsb' (start - n) len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (start + i < n) := by omega
  have hsub : start + i - n = (start - n) + i := by omega
  simp [hge, hsub]

private theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  ext i hi; simp

private theorem w6_encR_fields (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := encR f7 rs2 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    w.extractLsb' 25 7 = f7 := by
  dsimp only [encR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]

private theorem w6_encI_fields (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := encI imm rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    immI w = imm := by
  dsimp only [encI, immI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]

private theorem w6_encShift_fields (f6 : BitVec 6) (sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    let w := encShift f6 sh rs1 f3 rd
    w.extractLsb' 0 7 = 0x13#7 ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 6 = sh ∧
    w.extractLsb' 26 6 = f6 := by
  dsimp only [encShift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]

private theorem w6_encU_fields (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    let w := encU imm rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    immU w = imm := by
  dsimp only [encU, immU]
  refine ⟨?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]

private theorem w6_encB_fields (off : BitVec 13) (heven : off.getLsbD 0 = false)
    (rs2 rs1 : Reg) (f3 : BitVec 3) :
    let w := encB off rs2 rs1 f3
    w.extractLsb' 0 7 = 0x63#7 ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    immB w = off := by
  dsimp only [encB, immB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · have h31 : (off.extractLsb' 12 1 ++ off.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        off.extractLsb' 1 4 ++ off.extractLsb' 11 1 ++ 0x63#7).extractLsb' 31 1 = off.extractLsb' 12 1 := by
      rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]
    have h7 : (off.extractLsb' 12 1 ++ off.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        off.extractLsb' 1 4 ++ off.extractLsb' 11 1 ++ 0x63#7).extractLsb' 7 1 = off.extractLsb' 11 1 := by
      rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
    have h25 : (off.extractLsb' 12 1 ++ off.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        off.extractLsb' 1 4 ++ off.extractLsb' 11 1 ++ 0x63#7).extractLsb' 25 6 = off.extractLsb' 5 6 := by
      rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
    have h8 : (off.extractLsb' 12 1 ++ off.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        off.extractLsb' 1 4 ++ off.extractLsb' 11 1 ++ 0x63#7).extractLsb' 8 4 = off.extractLsb' 1 4 := by
      rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
          extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
    rw [h31, h7, h25, h8]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    interval_cases i
    · simp only [BitVec.getLsbD, show (0 : Nat) < 13 by decide, decide_true, Bool.true_and] at heven
      simp [BitVec.getElem_eq_testBit_toNat, heven]
    all_goals simp [BitVec.getElem_eq_testBit_toNat]

/-- Exact symbolic decode roundtrip for every `W6Encodable` instruction. -/
theorem decode_w6Encode (i : Instr) (h : W6Encodable i) :
    decodeInstruction (w6EncodeInstr i) = some (.base i) := by
  cases i with
  | LUI rd imm =>
    obtain ⟨h0, h1, h2⟩ := w6_encU_fields imm rd 0x37#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2]
  | SLL rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x00#7 rs2 rs1 1#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SLT rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x00#7 rs2 rs1 2#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SRL rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x00#7 rs2 rs1 5#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SRA rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x20#7 rs2 rs1 5#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | MULH rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x01#7 rs2 rs1 1#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | MULHSU rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x01#7 rs2 rs1 2#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | MULHU rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x01#7 rs2 rs1 3#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | DIV rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x01#7 rs2 rs1 4#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | REM rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encR_fields 0x01#7 rs2 rs1 6#3 rd 0x33#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SLTI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := w6_encI_fields imm rs1 2#3 rd 0x13#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | ORI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := w6_encI_fields imm rs1 6#3 rd 0x13#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | ANDI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := w6_encI_fields imm rs1 7#3 rd 0x13#7
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | SRAI rd rs1 sh =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w6_encShift_fields 0x10#6 sh rs1 5#3 rd
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | BLT rs1 rs2 off =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := w6_encB_fields off h rs2 rs1 4#3
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | BGE rs1 rs2 off =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := w6_encB_fields off h rs2 rs1 5#3
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | BGEU rs1 rs2 off =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := w6_encB_fields off h rs2 rs1 7#3
    simp [w6EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | _ => exact decode_encode _ h

/-- Lift `decode_w6Encode` over an entire instruction list. -/
theorem decode_w6Encode_list (instrs : List Instr) (h : ∀ x ∈ instrs, W6Encodable x) :
    (instrs.map w6EncodeInstr).map decodeInstruction = instrs.map (some ∘ Instruction.base) := by
  induction instrs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Function.comp_apply, decode_w6Encode x (h x (List.mem_cons_self ..)),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

#print axioms decode_w6Encode
#print axioms decode_w6Encode_list

end HermiteSVP.W6.Encode
