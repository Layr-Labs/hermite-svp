import RiscvMachine

/-!
# Constructive RV64IM Encoder and `decode_encode` Roundtrip

Covers the exact 20 RV64IM instruction forms emitted by `BkzProgram`
(matching `gen_bkz_rv64_w2.py --base ref-dim-1024-99 --tighten-lll none` bit-for-bit):
- R-type: `ADD`, `SUB`, `SLTU`, `XOR`, `OR`, `AND`, `MUL`, `DIVU`, `REMU`
- I-type: `ADDI`, `XORI`, `LD`, `JALR`
- Shift64: `SLLI`, `SRLI`
- S-type: `SD`
- B-type: `BEQ`, `BNE`, `BLTU` (even 13-bit offset)
- J-type: `JAL` (even 21-bit offset)

Proving `decode_encode` once symbolically lets `BkzProgram` verify all 1836
appended instructions parametrically for every `BkzConfig` in under a second,
with zero `native_decide` / `bv_decide` / extra axioms.
-/

set_option autoImplicit false

namespace HermiteSVP.Bkz.Encode

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP.Riscv

/-- 5-bit register number matching `RiscvZkvm.Interpreter.regOfBits`. -/
def regBits : Reg → BitVec 5
  | .x0  => 0#5  | .x1  => 1#5  | .x2  => 2#5  | .x3  => 3#5
  | .x4  => 4#5  | .x5  => 5#5  | .x6  => 6#5  | .x7  => 7#5
  | .x8  => 8#5  | .x9  => 9#5  | .x10 => 10#5 | .x11 => 11#5
  | .x12 => 12#5 | .x13 => 13#5 | .x14 => 14#5 | .x15 => 15#5
  | .x16 => 16#5 | .x17 => 17#5 | .x18 => 18#5 | .x19 => 19#5
  | .x20 => 20#5 | .x21 => 21#5 | .x22 => 22#5 | .x23 => 23#5
  | .x24 => 24#5 | .x25 => 25#5 | .x26 => 26#5 | .x27 => 27#5
  | .x28 => 28#5 | .x29 => 29#5 | .x30 => 30#5 | .x31 => 31#5

@[simp] theorem regOfBits_regBits (r : Reg) : regOfBits (regBits r) = r := by
  cases r <;> rfl

/-- R-type 32-bit encoding: `[31:25]=f7, [24:20]=rs2, [19:15]=rs1, [14:12]=f3, [11:7]=rd, [6:0]=op`. -/
def encR (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  f7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ regBits rd ++ op

/-- I-type 32-bit encoding: `[31:20]=imm, [19:15]=rs1, [14:12]=f3, [11:7]=rd, [6:0]=op`. -/
def encI (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ regBits rs1 ++ f3 ++ regBits rd ++ op

/-- RV64 shift-immediate encoding: `[31:26]=f6, [25:20]=shamt, [19:15]=rs1, [14:12]=f3, [11:7]=rd, [6:0]=0x13`. -/
def encShift (f6 : BitVec 6) (shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) : BitVec 32 :=
  f6 ++ shamt ++ regBits rs1 ++ f3 ++ regBits rd ++ 0x13#7

/-- S-type 32-bit encoding: `[31:25]=imm[11:5], [24:20]=rs2, [19:15]=rs1, [14:12]=f3, [11:7]=imm[4:0], [6:0]=0x23`. -/
def encS (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ 0x23#7

/-- B-type 32-bit encoding matching `immB`. -/
def encB (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) : BitVec 32 :=
  imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
    imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ 0x63#7

/-- J-type 32-bit encoding matching `immJ`. -/
def encJ (imm : BitVec 21) (rd : Reg) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
    imm.extractLsb' 12 8 ++ regBits rd ++ 0x6f#7

/-- Encode the 20 RV64IM instruction constructors used by `BkzProgram`. -/
def encodeInstr : Instr → BitVec 32
  | .ADD rd rs1 rs2  => encR 0x00#7 rs2 rs1 0#3 rd 0x33#7
  | .SUB rd rs1 rs2  => encR 0x20#7 rs2 rs1 0#3 rd 0x33#7
  | .SLTU rd rs1 rs2 => encR 0x00#7 rs2 rs1 3#3 rd 0x33#7
  | .XOR rd rs1 rs2  => encR 0x00#7 rs2 rs1 4#3 rd 0x33#7
  | .OR rd rs1 rs2   => encR 0x00#7 rs2 rs1 6#3 rd 0x33#7
  | .AND rd rs1 rs2  => encR 0x00#7 rs2 rs1 7#3 rd 0x33#7
  | .MUL rd rs1 rs2  => encR 0x01#7 rs2 rs1 0#3 rd 0x33#7
  | .DIVU rd rs1 rs2 => encR 0x01#7 rs2 rs1 5#3 rd 0x33#7
  | .REMU rd rs1 rs2 => encR 0x01#7 rs2 rs1 7#3 rd 0x33#7
  | .ADDI rd rs1 imm => encI imm rs1 0#3 rd 0x13#7
  | .XORI rd rs1 imm => encI imm rs1 4#3 rd 0x13#7
  | .LD rd rs1 imm   => encI imm rs1 3#3 rd 0x03#7
  | .JALR rd rs1 imm => encI imm rs1 0#3 rd 0x67#7
  | .SLLI rd rs1 sh  => encShift 0x00#6 sh rs1 1#3 rd
  | .SRLI rd rs1 sh  => encShift 0x00#6 sh rs1 5#3 rd
  | .SD rs1 rs2 imm  => encS imm rs2 rs1 3#3
  | .BEQ rs1 rs2 off => encB off rs2 rs1 0#3
  | .BNE rs1 rs2 off => encB off rs2 rs1 1#3
  | .BLTU rs1 rs2 off => encB off rs2 rs1 6#3
  | .JAL rd off      => encJ off rd
  | _                => 0#32

/-- Predicate identifying the instructions faithfully encoded by `encodeInstr`. -/
def Encodable : Instr → Prop
  | .ADD .. | .SUB .. | .SLTU .. | .XOR .. | .OR .. | .AND ..
  | .MUL .. | .DIVU .. | .REMU ..
  | .ADDI .. | .XORI .. | .LD .. | .JALR ..
  | .SLLI .. | .SRLI ..
  | .SD .. => True
  | .BEQ _ _ off | .BNE _ _ off | .BLTU _ _ off => off[0] = false
  | .JAL _ off => off[0] = false
  | _ => False

/-! ## Field Extraction Lemmas (Bit-Level, Zero Extra Axioms) -/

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
  ext i hi
  simp

private theorem encR_fields (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := encR f7 rs2 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    w.extractLsb' 25 7 = f7 := by
  dsimp only [encR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ 0 7 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 7 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 12 3 (by omega), extractLsb'_append_high _ _ 5 3 (by omega),
        extractLsb'_append_low _ _ 0 3 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 15 5 (by omega), extractLsb'_append_high _ _ 8 5 (by omega),
        extractLsb'_append_high _ _ 3 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 20 5 (by omega), extractLsb'_append_high _ _ 13 5 (by omega),
        extractLsb'_append_high _ _ 8 5 (by omega), extractLsb'_append_high _ _ 5 5 (by omega),
        extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 25 7 (by omega), extractLsb'_append_high _ _ 18 7 (by omega),
        extractLsb'_append_high _ _ 13 7 (by omega), extractLsb'_append_high _ _ 10 7 (by omega),
        extractLsb'_append_high _ _ 5 7 (by omega), extractLsb'_self]

private theorem encI_fields (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := encI imm rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    immI w = imm := by
  dsimp only [encI, immI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ 0 7 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 7 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 12 3 (by omega), extractLsb'_append_high _ _ 5 3 (by omega),
        extractLsb'_append_low _ _ 0 3 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 15 5 (by omega), extractLsb'_append_high _ _ 8 5 (by omega),
        extractLsb'_append_high _ _ 3 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 20 12 (by omega), extractLsb'_append_high _ _ 13 12 (by omega),
        extractLsb'_append_high _ _ 8 12 (by omega), extractLsb'_append_high _ _ 5 12 (by omega), extractLsb'_self]

private theorem encShift_fields (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    let w := encShift f6 shamt rs1 f3 rd
    w.extractLsb' 0 7 = 0x13#7 ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 6 = shamt ∧
    w.extractLsb' 26 6 = f6 := by
  dsimp only [encShift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ 0 7 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 7 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 12 3 (by omega), extractLsb'_append_high _ _ 5 3 (by omega),
        extractLsb'_append_low _ _ 0 3 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 15 5 (by omega), extractLsb'_append_high _ _ 8 5 (by omega),
        extractLsb'_append_high _ _ 3 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 20 6 (by omega), extractLsb'_append_high _ _ 13 6 (by omega),
        extractLsb'_append_high _ _ 8 6 (by omega), extractLsb'_append_high _ _ 5 6 (by omega),
        extractLsb'_append_low _ _ 0 6 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 26 6 (by omega), extractLsb'_append_high _ _ 19 6 (by omega),
        extractLsb'_append_high _ _ 14 6 (by omega), extractLsb'_append_high _ _ 11 6 (by omega),
        extractLsb'_append_high _ _ 6 6 (by omega), extractLsb'_self]

private theorem encS_fields (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) :
    let w := encS imm rs2 rs1 f3
    w.extractLsb' 0 7 = 0x23#7 ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    immS w = imm := by
  dsimp only [encS, immS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ 0 7 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 12 3 (by omega), extractLsb'_append_high _ _ 5 3 (by omega),
        extractLsb'_append_low _ _ 0 3 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 15 5 (by omega), extractLsb'_append_high _ _ 8 5 (by omega),
        extractLsb'_append_high _ _ 3 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 20 5 (by omega), extractLsb'_append_high _ _ 13 5 (by omega),
        extractLsb'_append_high _ _ 8 5 (by omega), extractLsb'_append_high _ _ 5 5 (by omega),
        extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · have hhi : (imm.extractLsb' 5 7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ 0x23#7).extractLsb' 25 7 =
        imm.extractLsb' 5 7 := by
      rw [extractLsb'_append_high _ _ 25 7 (by omega), extractLsb'_append_high _ _ 18 7 (by omega),
          extractLsb'_append_high _ _ 13 7 (by omega), extractLsb'_append_high _ _ 10 7 (by omega),
          extractLsb'_append_high _ _ 5 7 (by omega), extractLsb'_self]
    have hlo : (imm.extractLsb' 5 7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ 0x23#7).extractLsb' 7 5 =
        imm.extractLsb' 0 5 := by
      rw [extractLsb'_append_high _ _ 7 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
    rw [hhi, hlo]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h1 : i < 5
    · simp [h1]
    · have h2 : i - 5 < 7 := by omega
      have h3 : 5 + (i - 5) = i := by omega
      simp [h1, h2, h3]

private theorem encB_fields (imm : BitVec 13) (h0 : imm[0] = false) (rs2 rs1 : Reg) (f3 : BitVec 3) :
    let w := encB imm rs2 rs1 f3
    w.extractLsb' 0 7 = 0x63#7 ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    immB w = imm := by
  dsimp only [encB, immB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ 0 7 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 12 3 (by omega), extractLsb'_append_high _ _ 5 3 (by omega),
        extractLsb'_append_high _ _ 4 3 (by omega), extractLsb'_append_low _ _ 0 3 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 15 5 (by omega), extractLsb'_append_high _ _ 8 5 (by omega),
        extractLsb'_append_high _ _ 7 5 (by omega), extractLsb'_append_high _ _ 3 5 (by omega),
        extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 20 5 (by omega), extractLsb'_append_high _ _ 13 5 (by omega),
        extractLsb'_append_high _ _ 12 5 (by omega), extractLsb'_append_high _ _ 8 5 (by omega),
        extractLsb'_append_high _ _ 5 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · have hb12 : (imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ 0x63#7).extractLsb' 31 1 = imm.extractLsb' 12 1 := by
      rw [extractLsb'_append_high _ _ 31 1 (by omega), extractLsb'_append_high _ _ 24 1 (by omega),
          extractLsb'_append_high _ _ 23 1 (by omega), extractLsb'_append_high _ _ 19 1 (by omega),
          extractLsb'_append_high _ _ 16 1 (by omega), extractLsb'_append_high _ _ 11 1 (by omega),
          extractLsb'_append_high _ _ 6 1 (by omega), extractLsb'_self]
    have hb11 : (imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ 0x63#7).extractLsb' 7 1 = imm.extractLsb' 11 1 := by
      rw [extractLsb'_append_high _ _ 7 1 (by omega), extractLsb'_append_low _ _ 0 1 (by omega), extractLsb'_self]
    have hb10 : (imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ 0x63#7).extractLsb' 25 6 = imm.extractLsb' 5 6 := by
      rw [extractLsb'_append_high _ _ 25 6 (by omega), extractLsb'_append_high _ _ 18 6 (by omega),
          extractLsb'_append_high _ _ 17 6 (by omega), extractLsb'_append_high _ _ 13 6 (by omega),
          extractLsb'_append_high _ _ 10 6 (by omega), extractLsb'_append_high _ _ 5 6 (by omega),
          extractLsb'_append_low _ _ 0 6 (by omega), extractLsb'_self]
    have hb4 : (imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
        imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ 0x63#7).extractLsb' 8 4 = imm.extractLsb' 1 4 := by
      rw [extractLsb'_append_high _ _ 8 4 (by omega), extractLsb'_append_high _ _ 1 4 (by omega),
          extractLsb'_append_low _ _ 0 4 (by omega), extractLsb'_self]
    rw [hb12, hb11, hb10, hb4]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hzero : i = 0
    · simp only [hzero, Nat.zero_lt_one, ↓reduceIte]
      change (0#1).getLsbD 0 = imm.getLsbD 0
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_eq_getElem (by omega), h0]; simp
    · have h1 : ¬ (i < 1) := by omega
      by_cases h5 : i - 1 < 4
      · have heq : 1 + (i - 1) = i := by omega
        simp [h1, h5, heq]
      · by_cases h11 : i - 1 - 4 < 6
        · have heq : 5 + (i - 1 - 4) = i := by omega
          simp [h1, h5, h11, heq]
        · by_cases h12 : i - 1 - 4 - 6 < 1
          · have heq : 11 + (i - 1 - 4 - 6) = i := by omega
            simp [h1, h5, h11, h12, heq]
          · have hlt : i - 1 - 4 - 6 - 1 < 1 := by omega
            have heq : 12 + (i - 1 - 4 - 6 - 1) = i := by omega
            simp [h1, h5, h11, h12, hlt, heq]

private theorem encJ_fields (imm : BitVec 21) (h0 : imm[0] = false) (rd : Reg) :
    let w := encJ imm rd
    w.extractLsb' 0 7 = 0x6f#7 ∧
    w.extractLsb' 7 5 = regBits rd ∧
    immJ w = imm := by
  dsimp only [encJ, immJ]
  refine ⟨?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ 0 7 (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ 7 5 (by omega), extractLsb'_append_low _ _ 0 5 (by omega), extractLsb'_self]
  · have hj20 : (imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
        imm.extractLsb' 12 8 ++ regBits rd ++ 0x6f#7).extractLsb' 31 1 = imm.extractLsb' 20 1 := by
      rw [extractLsb'_append_high _ _ 31 1 (by omega), extractLsb'_append_high _ _ 24 1 (by omega),
          extractLsb'_append_high _ _ 19 1 (by omega), extractLsb'_append_high _ _ 11 1 (by omega),
          extractLsb'_append_high _ _ 10 1 (by omega), extractLsb'_self]
    have hj19 : (imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
        imm.extractLsb' 12 8 ++ regBits rd ++ 0x6f#7).extractLsb' 12 8 = imm.extractLsb' 12 8 := by
      rw [extractLsb'_append_high _ _ 12 8 (by omega), extractLsb'_append_high _ _ 5 8 (by omega),
          extractLsb'_append_low _ _ 0 8 (by omega), extractLsb'_self]
    have hj11 : (imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
        imm.extractLsb' 12 8 ++ regBits rd ++ 0x6f#7).extractLsb' 20 1 = imm.extractLsb' 11 1 := by
      rw [extractLsb'_append_high _ _ 20 1 (by omega), extractLsb'_append_high _ _ 13 1 (by omega),
          extractLsb'_append_high _ _ 8 1 (by omega), extractLsb'_append_low _ _ 0 1 (by omega), extractLsb'_self]
    have hj10 : (imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
        imm.extractLsb' 12 8 ++ regBits rd ++ 0x6f#7).extractLsb' 21 10 = imm.extractLsb' 1 10 := by
      rw [extractLsb'_append_high _ _ 21 10 (by omega), extractLsb'_append_high _ _ 14 10 (by omega),
          extractLsb'_append_high _ _ 9 10 (by omega), extractLsb'_append_high _ _ 1 10 (by omega),
          extractLsb'_append_low _ _ 0 10 (by omega), extractLsb'_self]
    rw [hj20, hj19, hj11, hj10]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hzero : i = 0
    · simp only [hzero, Nat.zero_lt_one, ↓reduceIte]
      change (0#1).getLsbD 0 = imm.getLsbD 0
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_eq_getElem (by omega), h0]; simp
    · have h1 : ¬ (i < 1) := by omega
      by_cases h11 : i - 1 < 10
      · have heq : 1 + (i - 1) = i := by omega
        simp [h1, h11, heq]
      · by_cases h12 : i - 1 - 10 < 1
        · have heq : 11 + (i - 1 - 10) = i := by omega
          simp [h1, h11, h12, heq]
        · by_cases h20 : i - 1 - 10 - 1 < 8
          · have heq : 12 + (i - 1 - 10 - 1) = i := by omega
            simp [h1, h11, h12, h20, heq]
          · have hlt : i - 1 - 10 - 1 - 8 < 1 := by omega
            have heq : 20 + (i - 1 - 10 - 1 - 8) = i := by omega
            simp [h1, h11, h12, h20, hlt, heq]

/-! ## Main Roundtrip Theorem -/

/-- Symbolic decode-after-encode theorem for all 20 BKZ instructions. -/
theorem decode_encode (instr : Instr) (h : Encodable instr) :
    decodeInstruction (encodeInstr instr) = some (.base instr) := by
  cases instr with
  | ADD rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x00#7 rs2 rs1 0#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SUB rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x20#7 rs2 rs1 0#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SLTU rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x00#7 rs2 rs1 3#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | XOR rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x00#7 rs2 rs1 4#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | OR rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x00#7 rs2 rs1 6#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | AND rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x00#7 rs2 rs1 7#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | MUL rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x01#7 rs2 rs1 0#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | DIVU rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x01#7 rs2 rs1 5#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | REMU rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encR_fields 0x01#7 rs2 rs1 7#3 rd 0x33#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | ADDI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encI_fields imm rs1 0#3 rd 0x13#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | XORI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encI_fields imm rs1 4#3 rd 0x13#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | LD rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encI_fields imm rs1 3#3 rd 0x03#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | JALR rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encI_fields imm rs1 0#3 rd 0x67#7
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | SLLI rd rs1 sh =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encShift_fields 0x00#6 sh rs1 1#3 rd
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SRLI rd rs1 sh =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := encShift_fields 0x00#6 sh rs1 5#3 rd
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]
  | SD rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encS_fields imm rs2 rs1 3#3
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | BEQ rs1 rs2 off =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encB_fields off h rs2 rs1 0#3
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | BNE rs1 rs2 off =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encB_fields off h rs2 rs1 1#3
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | BLTU rs1 rs2 off =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := encB_fields off h rs2 rs1 6#3
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4]
  | JAL rd off =>
    obtain ⟨h0, h1, h2⟩ := encJ_fields off h rd
    simp [encodeInstr, decodeInstruction, decode, h0, h1, h2]
  | _ => cases h

/-- Lift `decode_encode` over a whole instruction list. -/
theorem decode_encode_list (instrs : List Instr) (h : ∀ x ∈ instrs, Encodable x) :
    (instrs.map encodeInstr).map decodeInstruction = instrs.map (some ∘ Instruction.base) := by
  induction instrs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Function.comp_apply, decode_encode x (h x (List.mem_cons_self ..)),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

end HermiteSVP.Bkz.Encode

#print axioms HermiteSVP.Bkz.Encode.decode_encode
#print axioms HermiteSVP.Bkz.Encode.decode_encode_list
