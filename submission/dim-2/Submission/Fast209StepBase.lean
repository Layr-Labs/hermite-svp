import Submission.Fast209Code
import Submission.Fast209Input
import Submission.Fast209Potential

namespace HermiteSVP.Fast209

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

def pack (u : Vec2) : Int := u.x + u.y * (2^32 : Nat)

lemma pack_subMul (u v : Vec2) (q : Int) :
    BitVec.ofInt 64 (pack v) - BitVec.ofInt 64 q * BitVec.ofInt 64 (pack u) =
      BitVec.ofInt 64 (pack (v.subMul q u)) := by
  rw [ofInt_mul, ofInt_sub]
  unfold pack Vec2.subMul
  congr 1; ring

lemma pack_addMul (u v : Vec2) (q : Int) :
    BitVec.ofInt 64 (pack v) + BitVec.ofInt 64 q * BitVec.ofInt 64 (pack u) =
      BitVec.ofInt 64 (pack (v.subMul (-q) u)) := by
  rw [ofInt_mul, ofInt_add]
  unfold pack Vec2.subMul
  congr 1; ring

abbrev pcOf (idx : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * idx)

def off13 (fromIdx toIdx : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (if fromIdx ≤ toIdx then 4 * (toIdx - fromIdx) else 8192 - 4 * (fromIdx - toIdx))

def off21 (fromIdx toIdx : Nat) : BitVec 21 :=
  BitVec.ofNat 21 (if fromIdx ≤ toIdx then 4 * (toIdx - fromIdx) else 2097152 - 4 * (fromIdx - toIdx))

lemma pcOf_add4 (idx : Nat) (_h : idx < 950) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pcOf, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

lemma off13_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 950) (h2 : toIdx < 950) :
    off13 fromIdx toIdx = BitVec.ofInt 13 (4 * (toIdx : Int) - 4 * (fromIdx : Int)) := by
  apply BitVec.eq_of_toNat_eq
  unfold off13
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h8 : ((2^13 : Nat) : Int) = 8192 := by norm_num
  rw [h8]
  split
  · omega
  · have hmod : (4 * (toIdx : Int) - 4 * (fromIdx : Int)) % 8192 =
        8192 - 4 * ((fromIdx - toIdx : Nat) : Int) := by
      have : 4 * (toIdx : Int) - 4 * (fromIdx : Int) =
          (8192 - 4 * ((fromIdx - toIdx : Nat) : Int)) + (-1) * 8192 := by omega
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; omega

lemma off21_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 950) (h2 : toIdx < 950) :
    off21 fromIdx toIdx = BitVec.ofInt 21 (4 * (toIdx : Int) - 4 * (fromIdx : Int)) := by
  apply BitVec.eq_of_toNat_eq
  unfold off21
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have h21 : ((2^21 : Nat) : Int) = 2097152 := by norm_num
  rw [h21]
  split
  · omega
  · have hmod : (4 * (toIdx : Int) - 4 * (fromIdx : Int)) % 2097152 =
        2097152 - 4 * ((fromIdx - toIdx : Nat) : Int) := by
      have : 4 * (toIdx : Int) - 4 * (fromIdx : Int) =
          (2097152 - 4 * ((fromIdx - toIdx : Nat) : Int)) + (-1) * 2097152 := by omega
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; omega

lemma pcOf_add_off13 (fromIdx toIdx : Nat) (h1 : fromIdx < 950) (h2 : toIdx < 950) :
    pcOf fromIdx + signExtend13 (off13 fromIdx toIdx) = pcOf toIdx := by
  rw [off13_eq_ofInt fromIdx toIdx h1 h2]
  have hd : -(2^12 : Int) ≤ 4 * (toIdx : Int) - 4 * (fromIdx : Int) ∧
      4 * (toIdx : Int) - 4 * (fromIdx : Int) < 2^12 := by omega
  have hse : signExtend13 (BitVec.ofInt 13 (4 * (toIdx : Int) - 4 * (fromIdx : Int))) =
      BitVec.ofInt 64 (4 * (toIdx : Int) - 4 * (fromIdx : Int)) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend13
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hd.1 hd.2,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [hse]
  have hf : pcOf fromIdx = BitVec.ofInt 64 (0x1000 + 4 * (fromIdx : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  have ht : pcOf toIdx = BitVec.ofInt 64 (0x1000 + 4 * (toIdx : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  rw [hf, ht, ofInt_add]; congr 1; ring

lemma pcOf_add_off21 (fromIdx toIdx : Nat) (h1 : fromIdx < 950) (h2 : toIdx < 950) :
    pcOf fromIdx + signExtend21 (off21 fromIdx toIdx) = pcOf toIdx := by
  rw [off21_eq_ofInt fromIdx toIdx h1 h2]
  have hd : -(2^20 : Int) ≤ 4 * (toIdx : Int) - 4 * (fromIdx : Int) ∧
      4 * (toIdx : Int) - 4 * (fromIdx : Int) < 2^20 := by omega
  have hse : signExtend21 (BitVec.ofInt 21 (4 * (toIdx : Int) - 4 * (fromIdx : Int))) =
      BitVec.ofInt 64 (4 * (toIdx : Int) - 4 * (fromIdx : Int)) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend21
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hd.1 hd.2,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [hse]
  have hf : pcOf fromIdx = BitVec.ofInt 64 (0x1000 + 4 * (fromIdx : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  have ht : pcOf toIdx = BitVec.ofInt 64 (0x1000 + 4 * (toIdx : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  rw [hf, ht, ofInt_add]; congr 1; ring

/-- Parametric configuration of the 4 100%-symmetric loop states `(A_pos, B_neg, A_neg, B_pos)`. -/
structure StateCfg where
  isRoleA  : Bool
  isPos    : Bool
  idxMain  : Nat
  idxGe6   : Nat
  idxExitU : Nat
  idxExitV : Nat
  idxSame  : Nat
  idxAlt   : Nat
  deriving DecidableEq

def StateCfg.uReg (c : StateCfg) : Reg := if c.isRoleA then .x8 else .x9
def StateCfg.vReg (c : StateCfg) : Reg := if c.isRoleA then .x9 else .x8
def StateCfg.nuReg (c : StateCfg) : Reg := if c.isRoleA then .x20 else .x21
def StateCfg.nvReg (c : StateCfg) : Reg := if c.isRoleA then .x21 else .x20
def StateCfg.dinReg (c : StateCfg) : Reg := if c.isRoleA then .x6 else .x7
def StateCfg.doutReg (c : StateCfg) : Reg := if c.isRoleA then .x7 else .x6
def StateCfg.sgn (c : StateCfg) : Int := if c.isPos then 1 else -1
def StateCfg.vop (c : StateCfg) (rd rs1 rs2 : Reg) : Instr :=
  if c.isPos then .SUB rd rs1 rs2 else .ADD rd rs1 rs2

def StateCfg.idxGe5   (c : StateCfg) : Nat := c.idxMain + 10
def StateCfg.idxQ3a   (c : StateCfg) : Nat := c.idxMain + 12
def StateCfg.idxGe7   (c : StateCfg) : Nat := c.idxGe6 + 11
def StateCfg.idxQ5    (c : StateCfg) : Nat := c.idxGe6 + 23
def StateCfg.idxGe11  (c : StateCfg) : Nat := c.idxGe6 + 34
def StateCfg.idxGe13  (c : StateCfg) : Nat := c.idxGe6 + 46
def StateCfg.idxQ7s   (c : StateCfg) : Nat := c.idxGe6 + 60
def StateCfg.idxQ8    (c : StateCfg) : Nat := c.idxGe6 + 62
def StateCfg.idxGe17  (c : StateCfg) : Nat := c.idxGe6 + 72
def StateCfg.idxQ9s   (c : StateCfg) : Nat := c.idxGe6 + 88
def StateCfg.idxQ10   (c : StateCfg) : Nat := c.idxGe6 + 90
def StateCfg.idxGe21  (c : StateCfg) : Nat := c.idxGe6 + 100
def StateCfg.idxQ11s  (c : StateCfg) : Nat := c.idxGe6 + 115
def StateCfg.idxQ12   (c : StateCfg) : Nat := c.idxGe6 + 117
def StateCfg.idxQ1314 (c : StateCfg) : Nat := c.idxGe6 + 129
def StateCfg.idxQ13s  (c : StateCfg) : Nat := c.idxGe6 + 143
def StateCfg.idxQ14a  (c : StateCfg) : Nat := c.idxGe6 + 145
def StateCfg.idxDiv   (c : StateCfg) : Nat := c.idxGe6 + 155
def StateCfg.idxDivs  (c : StateCfg) : Nat := c.idxGe6 + 168

def cfgApos : StateCfg := ⟨true,  true,  122, 206, 546, 554, 185, 143⟩
def cfgBneg : StateCfg := ⟨false, false, 143, 376, 554, 546, 164, 122⟩
def cfgAneg : StateCfg := ⟨true,  false, 164, 567, 546, 554, 143, 185⟩
def cfgBpos : StateCfg := ⟨false, true,  185, 737, 554, 546, 122, 164⟩

def stateCfg (roleA isPos : Bool) : StateCfg :=
  match roleA, isPos with
  | true,  true  => cfgApos
  | true,  false => cfgAneg
  | false, true  => cfgBpos
  | false, false => cfgBneg

def hotPart (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 0,  .SLLI .x28 c.nuReg 2),
    (m + 1,  .SUB  c.doutReg c.dinReg .x28),
    (m + 2,  .BGE  c.doutReg c.nuReg (off13 (m + 2) c.idxGe5)),
    (m + 3,  .ADD  .x29 c.dinReg c.doutReg),
    (m + 4,  .SUB  c.nvReg c.nvReg .x29),
    (m + 5,  .BGEU c.nvReg c.nuReg (off13 (m + 5) c.idxExitU)),
    (m + 6,  .SLLI .x29 c.uReg 1),
    (m + 7,  c.vop c.vReg c.vReg .x29),
    (m + 8,  .BLT  .x0 c.doutReg (off13 (m + 8) c.idxSame)),
    (m + 9,  .JAL  .x0 (off21 (m + 9) c.idxExitV)),
    (m + 10, .SUB  .x29 c.doutReg c.nuReg),
    (m + 11, .BGE  .x29 c.nuReg (off13 (m + 11) c.idxGe6)),
    (m + 12, .ADD  .x28 c.doutReg .x29),
    (m + 13, .SUB  c.doutReg c.nuReg .x29),
    (m + 14, .ADD  .x28 .x28 c.dinReg),
    (m + 15, .SUB  c.nvReg c.nvReg .x28),
    (m + 16, .SLLI .x29 c.uReg 1),
    (m + 17, .ADD  .x29 .x29 c.uReg),
    (m + 18, c.vop c.vReg c.vReg .x29),
    (m + 19, .BLTU c.nvReg c.nuReg (off13 (m + 19) c.idxAlt)),
    (m + 20, .JAL  .x0 (off21 (m + 20) c.idxExitU)) ]

def ge6Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxGe6
  [ (g + 0,  .SUB  .x30 .x29 c.nuReg),
    (g + 1,  .BGE  .x30 c.nuReg (off13 (g + 1) c.idxGe7)),
    (g + 2,  .ADD  .x28 c.doutReg .x29),
    (g + 3,  .ADD  .x28 .x28 c.dinReg),
    (g + 4,  .SUB  c.nvReg c.nvReg .x28),
    (g + 5,  .SLLI .x29 c.uReg 1),
    (g + 6,  .ADD  .x29 .x29 c.uReg),
    (g + 7,  c.vop c.vReg c.vReg .x29),
    (g + 8,  .ADDI c.doutReg .x30 0#12),
    (g + 9,  .BLTU c.nvReg c.nuReg (off13 (g + 9) c.idxSame)),
    (g + 10, .JAL  .x0 (off21 (g + 10) c.idxExitU)) ]

def ge7Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxGe7
  [ (g + 0,  .ADD  .x31 .x28 c.nuReg),
    (g + 1,  .BGE  .x30 .x31 (off13 (g + 1) c.idxGe11)),
    (g + 2,  .BGE  .x29 .x28 (off13 (g + 2) c.idxQ5)),
    (g + 3,  .SLLI .x31 c.doutReg 2),
    (g + 4,  .SUB  c.nvReg c.nvReg .x31),
    (g + 5,  .BGEU c.nvReg c.nuReg (off13 (g + 5) c.idxExitU)),
    (g + 6,  .SUB  c.doutReg .x28 c.doutReg),
    (g + 7,  .SLLI .x30 c.uReg 2),
    (g + 8,  c.vop c.vReg c.vReg .x30),
    (g + 9,  .BLT  .x0 c.doutReg (off13 (g + 9) c.idxAlt)),
    (g + 10, .SUB  c.doutReg .x0 c.doutReg),
    (g + 11, .JAL  .x0 (off21 (g + 11) c.idxSame)) ]

def q5Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxQ5
  [ (g + 0,  .SLLI .x31 .x29 2),
    (g + 1,  .ADD  .x31 .x31 .x29),
    (g + 2,  .SUB  c.nvReg c.nvReg .x31),
    (g + 3,  .BGEU c.nvReg c.nuReg (off13 (g + 3) c.idxExitU)),
    (g + 4,  .SUB  c.doutReg .x28 .x30),
    (g + 5,  .SLLI .x31 c.uReg 2),
    (g + 6,  .ADD  .x31 .x31 c.uReg),
    (g + 7,  c.vop c.vReg c.vReg .x31),
    (g + 8,  .BLT  .x0 c.doutReg (off13 (g + 8) c.idxAlt)),
    (g + 9,  .SUB  c.doutReg .x0 c.doutReg),
    (g + 10, .JAL  .x0 (off21 (g + 10) c.idxSame)) ]

def ge11Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxGe11
  [ (g + 0,  .SLLI .x18 .x28 1),
    (g + 1,  .SUB  c.doutReg c.doutReg .x18),
    (g + 2,  .BGE  c.doutReg c.nuReg (off13 (g + 2) c.idxGe13)),
    (g + 3,  .ADDI .x31 .x0 6#12),
    (g + 4,  .MUL  .x29 .x30 .x31),
    (g + 5,  .SUB  c.nvReg c.nvReg .x29),
    (g + 6,  .BGEU c.nvReg c.nuReg (off13 (g + 6) c.idxExitU)),
    (g + 7,  .MUL  .x29 c.uReg .x31),
    (g + 8,  c.vop c.vReg c.vReg .x29),
    (g + 9,  .BGE  c.doutReg .x0 (off13 (g + 9) c.idxSame)),
    (g + 10, .SUB  c.doutReg .x0 c.doutReg),
    (g + 11, .JAL  .x0 (off21 (g + 11) c.idxAlt)) ]

def ge13Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxGe13
  [ (g + 0,  .BGE  c.doutReg .x31 (off13 (g + 0) c.idxGe17)),
    (g + 1,  .SUB  .x19 .x28 c.nuReg),
    (g + 2,  .BGE  c.doutReg .x19 (off13 (g + 2) c.idxQ8)),
    (g + 3,  .SUB  .x28 .x30 c.nuReg),
    (g + 4,  .SLLI .x29 .x28 3),
    (g + 5,  .SUB  .x29 .x29 .x28),
    (g + 6,  .SUB  c.nvReg c.nvReg .x29),
    (g + 7,  .BGEU c.nvReg c.nuReg (off13 (g + 7) c.idxExitU)),
    (g + 8,  .SLLI .x29 c.uReg 3),
    (g + 9,  .SUB  .x29 .x29 c.uReg),
    (g + 10, c.vop c.vReg c.vReg .x29),
    (g + 11, .BGE  .x30 .x18 (off13 (g + 11) c.idxQ7s)),
    (g + 12, .SUB  c.doutReg .x18 .x30),
    (g + 13, .JAL  .x0 (off21 (g + 13) c.idxAlt)),
    (g + 14, .SUB  c.doutReg .x30 .x18),
    (g + 15, .JAL  .x0 (off21 (g + 15) c.idxSame)) ]

def q8Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxQ8
  [ (g + 0,  .SUB  c.doutReg .x28 c.doutReg),
    (g + 1,  .SUB  .x28 c.dinReg c.doutReg),
    (g + 2,  .SLLI .x28 .x28 2),
    (g + 3,  .SUB  c.nvReg c.nvReg .x28),
    (g + 4,  .BGEU c.nvReg c.nuReg (off13 (g + 4) c.idxExitU)),
    (g + 5,  .SLLI .x28 c.uReg 3),
    (g + 6,  c.vop c.vReg c.vReg .x28),
    (g + 7,  .BLT  .x0 c.doutReg (off13 (g + 7) c.idxAlt)),
    (g + 8,  .SUB  c.doutReg .x0 c.doutReg),
    (g + 9,  .JAL  .x0 (off21 (g + 9) c.idxSame)) ]

def ge17Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxGe17
  [ (g + 0,  .SUB  c.doutReg c.doutReg .x18),
    (g + 1,  .BGE  c.doutReg c.nuReg (off13 (g + 1) c.idxGe21)),
    (g + 2,  .ADD  .x19 c.doutReg c.nuReg),
    (g + 3,  .BGE  .x19 .x0 (off13 (g + 3) c.idxQ10)),
    (g + 4,  .SUB  .x30 .x30 .x28),
    (g + 5,  .ADD  .x29 .x30 c.nuReg),
    (g + 6,  .SLLI .x28 .x29 3),
    (g + 7,  .ADD  .x28 .x28 .x29),
    (g + 8,  .SUB  c.nvReg c.nvReg .x28),
    (g + 9,  .BGEU c.nvReg c.nuReg (off13 (g + 9) c.idxExitU)),
    (g + 10, .SLLI .x28 c.uReg 3),
    (g + 11, .ADD  .x28 .x28 c.uReg),
    (g + 12, c.vop c.vReg c.vReg .x28),
    (g + 13, .BGE  .x30 .x18 (off13 (g + 13) c.idxQ9s)),
    (g + 14, .SUB  c.doutReg .x18 .x30),
    (g + 15, .JAL  .x0 (off21 (g + 15) c.idxAlt)),
    (g + 16, .SUB  c.doutReg .x30 .x18),
    (g + 17, .JAL  .x0 (off21 (g + 17) c.idxSame)) ]

def q10Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxQ10
  [ (g + 0,  .SUB  .x29 .x30 .x28),
    (g + 1,  .ADDI .x28 .x0 10#12),
    (g + 2,  .MUL  .x30 .x29 .x28),
    (g + 3,  .SUB  c.nvReg c.nvReg .x30),
    (g + 4,  .BGEU c.nvReg c.nuReg (off13 (g + 4) c.idxExitU)),
    (g + 5,  .MUL  .x30 c.uReg .x28),
    (g + 6,  c.vop c.vReg c.vReg .x30),
    (g + 7,  .BGE  c.doutReg .x0 (off13 (g + 7) c.idxSame)),
    (g + 8,  .SUB  c.doutReg .x0 c.doutReg),
    (g + 9,  .JAL  .x0 (off21 (g + 9) c.idxAlt)) ]

def ge21Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxGe21
  [ (g + 0,  .BGE  c.doutReg .x18 (off13 (g + 0) c.idxDiv)),
    (g + 1,  .BGE  c.doutReg .x31 (off13 (g + 1) c.idxQ1314)),
    (g + 2,  .SUB  .x19 .x28 c.nuReg),
    (g + 3,  .BGE  c.doutReg .x19 (off13 (g + 3) c.idxQ12)),
    (g + 4,  .SUB  .x29 .x30 .x31),
    (g + 5,  .ADDI .x28 .x0 11#12),
    (g + 6,  .MUL  .x30 .x29 .x28),
    (g + 7,  .SUB  c.nvReg c.nvReg .x30),
    (g + 8,  .BGEU c.nvReg c.nuReg (off13 (g + 8) c.idxExitU)),
    (g + 9,  .MUL  .x30 c.uReg .x28),
    (g + 10, c.vop c.vReg c.vReg .x30),
    (g + 11, .SLLI .x28 c.nuReg 1),
    (g + 12, .BGE  c.doutReg .x28 (off13 (g + 12) c.idxQ11s)),
    (g + 13, .SUB  c.doutReg .x28 c.doutReg),
    (g + 14, .JAL  .x0 (off21 (g + 14) c.idxAlt)),
    (g + 15, .SUB  c.doutReg c.doutReg .x28),
    (g + 16, .JAL  .x0 (off21 (g + 16) c.idxSame)) ]

def q12Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxQ12
  [ (g + 0,  .SUB  c.doutReg .x28 c.doutReg),
    (g + 1,  .SUB  .x29 c.dinReg c.doutReg),
    (g + 2,  .ADDI .x28 .x0 6#12),
    (g + 3,  .MUL  .x30 .x29 .x28),
    (g + 4,  .SUB  c.nvReg c.nvReg .x30),
    (g + 5,  .BGEU c.nvReg c.nuReg (off13 (g + 5) c.idxExitU)),
    (g + 6,  .SLLI .x29 c.uReg 1),
    (g + 7,  .MUL  .x30 .x29 .x28),
    (g + 8,  c.vop c.vReg c.vReg .x30),
    (g + 9,  .BLT  .x0 c.doutReg (off13 (g + 9) c.idxAlt)),
    (g + 10, .SUB  c.doutReg .x0 c.doutReg),
    (g + 11, .JAL  .x0 (off21 (g + 11) c.idxSame)) ]

def q1314Part (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxQ1314
  [ (g + 0,  .SUB  c.doutReg c.doutReg .x31),
    (g + 1,  .SLLI .x19 c.nuReg 1),
    (g + 2,  .BGE  c.doutReg .x19 (off13 (g + 2) c.idxQ14a)),
    (g + 3,  .SUB  .x29 .x30 .x18),
    (g + 4,  .ADD  .x29 .x29 c.nuReg),
    (g + 5,  .ADDI .x28 .x0 13#12),
    (g + 6,  .MUL  .x30 .x29 .x28),
    (g + 7,  .SUB  c.nvReg c.nvReg .x30),
    (g + 8,  .BGEU c.nvReg c.nuReg (off13 (g + 8) c.idxExitU)),
    (g + 9,  .MUL  .x30 c.uReg .x28),
    (g + 10, c.vop c.vReg c.vReg .x30),
    (g + 11, .BGE  c.doutReg c.nuReg (off13 (g + 11) c.idxQ13s)),
    (g + 12, .SUB  c.doutReg c.nuReg c.doutReg),
    (g + 13, .JAL  .x0 (off21 (g + 13) c.idxAlt)),
    (g + 14, .SUB  c.doutReg c.doutReg c.nuReg),
    (g + 15, .JAL  .x0 (off21 (g + 15) c.idxSame)) ]

def q14aPart (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxQ14a
  [ (g + 0,  .SUB  .x29 .x30 .x18),
    (g + 1,  .ADDI .x28 .x0 14#12),
    (g + 2,  .MUL  .x30 .x29 .x28),
    (g + 3,  .SUB  c.nvReg c.nvReg .x30),
    (g + 4,  .MUL  .x30 c.uReg .x28),
    (g + 5,  c.vop c.vReg c.vReg .x30),
    (g + 6,  .ADD  .x28 .x19 c.nuReg),
    (g + 7,  .SUB  c.doutReg .x28 c.doutReg),
    (g + 8,  .BLTU c.nvReg c.nuReg (off13 (g + 8) c.idxAlt)),
    (g + 9,  .JAL  .x0 (off21 (g + 9) c.idxExitU)) ]

def divPart (c : StateCfg) : List (Nat × Instr) :=
  let g := c.idxDiv
  [ (g + 0,  .ADD  .x28 c.dinReg c.nuReg),
    (g + 1,  .SRLI .x28 .x28 1),
    (g + 2,  .DIVU .x28 .x28 c.nuReg),
    (g + 3,  .MUL  .x29 .x28 c.nuReg),
    (g + 4,  .SUB  .x31 c.dinReg .x29),
    (g + 5,  .MUL  .x30 .x28 .x31),
    (g + 6,  .SUB  c.nvReg c.nvReg .x30),
    (g + 7,  .BGEU c.nvReg c.nuReg (off13 (g + 7) c.idxExitU)),
    (g + 8,  .MUL  .x30 .x28 c.uReg),
    (g + 9,  c.vop c.vReg c.vReg .x30),
    (g + 10, .BGE  .x31 .x29 (off13 (g + 10) c.idxDivs)),
    (g + 11, .SUB  c.doutReg .x29 .x31),
    (g + 12, .JAL  .x0 (off21 (g + 12) c.idxAlt)),
    (g + 13, .SUB  c.doutReg .x31 .x29),
    (g + 14, .JAL  .x0 (off21 (g + 14) c.idxSame)) ]

def instrMatches (idx : Nat) (ins : Instr) : Bool :=
  match codeGet idx >>= decodeInstruction with
  | some (.base i) => decide (i = ins)
  | _ => false

def checkList (l : List (Nat × Instr)) : Bool :=
  l.all (fun p => instrMatches p.1 p.2)

lemma fetch_of_instrMatches {s : State} {idx : Nat} {ins : Instr}
    (hm : instrMatches idx ins = true) (hpc : s.pc = pcOf idx) (hlt : idx < 950) :
    fetch image s = some (.base ins) := by
  unfold instrMatches at hm
  cases h : codeGet idx >>= decodeInstruction with
  | none => rw [h] at hm; simp at hm
  | some x =>
    rw [h] at hm
    cases x with
    | base i =>
      simp only [decide_eq_true_eq] at hm
      subst hm
      have hpc' : s.pc.toNat = 0x1000 + 4 * idx := by
        rw [hpc]; simp [pcOf, BitVec.toNat_ofNat]; omega
      unfold fetch
      have hge : 0x1000 ≤ s.pc.toNat := by omega
      have hmod : s.pc.toNat % 4 = 0 := by omega
      have hdiv : (s.pc.toNat - 0x1000) / 4 = idx := by omega
      simp only [hge, hmod, and_self, ↓reduceIte, hdiv, image_code_get]
      cases hcode : codeGet idx with
      | none => simp [hcode] at h
      | some w => simp [hcode] at h ⊢; exact h
    | word _ _ _ _ => simp at hm
    | sraiw _ _ _ => simp at hm

lemma instrMatches_of_mem {l : List (Nat × Instr)} {p : Nat × Instr}
    (hcheck : checkList l = true) (hmem : p ∈ l) : instrMatches p.1 p.2 = true :=
  List.all_eq_true.mp hcheck p hmem

lemma instr_of_mem {l : List (Nat × Instr)} (hcheck : checkList l = true)
    (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ l) : instrMatches idx ins = true :=
  instrMatches_of_mem hcheck hm

theorem check_hot (roleA isPos : Bool) : checkList (hotPart (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_ge6 (roleA isPos : Bool) : checkList (ge6Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_ge7 (roleA isPos : Bool) : checkList (ge7Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q5 (roleA isPos : Bool) : checkList (q5Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_ge11 (roleA isPos : Bool) : checkList (ge11Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_ge13 (roleA isPos : Bool) : checkList (ge13Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q8 (roleA isPos : Bool) : checkList (q8Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_ge17 (roleA isPos : Bool) : checkList (ge17Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q10 (roleA isPos : Bool) : checkList (q10Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_ge21 (roleA isPos : Bool) : checkList (ge21Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q12 (roleA isPos : Bool) : checkList (q12Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q1314 (roleA isPos : Bool) : checkList (q1314Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q14a (roleA isPos : Bool) : checkList (q14aPart (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_div (roleA isPos : Bool) : checkList (divPart (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide

/-- Loop invariant at the entry of `stateCfg roleA isPos` (`pcOf c.idxMain`). -/
structure LoopInv (roleA isPos : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop where
  pc   : s.pc = pcOf (stateCfg roleA isPos).idxMain
  a1   : s.getReg .x11 = BitVec.ofNat 64 outBase
  up   : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u)
  vp   : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v)
  nu   : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm
  nv   : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm
  d2   : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v))

/-- Exit invariant at `exit_A` (`idx = 546`) or `exit_B` (`idx = 554`). -/
structure ExitInv (isRoleA : Bool) (w : Vec2) (outBase : Nat) (s : State) : Prop where
  pc : s.pc = pcOf (if isRoleA then 546 else 554)
  a1 : s.getReg .x11 = BitVec.ofNat 64 outBase
  wp : s.getReg (if isRoleA then .x8 else .x9) = BitVec.ofInt 64 (pack w)

lemma vop_pack (c : StateCfg) (u v : Vec2) (q : Int) :
    (if c.isPos then
      BitVec.ofInt 64 (pack v) - BitVec.ofInt 64 (q * pack u)
     else
      BitVec.ofInt 64 (pack v) + BitVec.ofInt 64 (q * pack u)) =
    BitVec.ofInt 64 (pack (v.subMul (c.sgn * q) u)) := by
  cases h : c.isPos
  · simp [StateCfg.sgn, h, ← ofInt_mul, pack_addMul]
  · simp [StateCfg.sgn, h, ← ofInt_mul, pack_subMul]

/-! ### Single-instruction opaque execution primitives -/

section Primitives

private lemma getReg_setReg_ne (s : State) (rd r : Reg) (v : Word) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  unfold MachineState.getReg MachineState.setReg
  split
  · rfl
  · split
    · rfl
    · simp [hne]

private lemma getReg_setReg_eq (s : State) (rd : Reg) (v : Word) (hnz : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  cases rd <;> simp_all [MachineState.getReg, MachineState.setReg]

lemma run_slli (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hm : instrMatches idx (.SLLI rd rs1 sh) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 <<< sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.SLLI rd rs1 sh),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_srli (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hm : instrMatches idx (.SRLI rd rs1 sh) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 >>> sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.SRLI rd rs1 sh),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_addi (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hm : instrMatches idx (.ADDI rd rs1 imm) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 + signExtend12 imm ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.ADDI rd rs1 imm),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_add (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (.ADD rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 + s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.ADD rd rs1 rs2),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_sub (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (.SUB rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 - s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.SUB rd rs1 rs2),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_vop (regs : MemoryRegions) {s : State} {c : StateCfg} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (c.vop rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = (if c.isPos then s.getReg rs1 - s.getReg rs2 else s.getReg rs1 + s.getReg rs2) ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  cases hp : c.isPos
  · simp only [StateCfg.vop, hp, Bool.false_eq_true, ↓reduceIte] at hm ⊢
    exact run_add regs hm hpc hlt hnz
  · simp only [StateCfg.vop, hp, ↓reduceIte] at hm ⊢
    exact run_sub regs hm hpc hlt hnz

lemma run_mul (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (.MUL rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 2 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 * s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.MUL rd rs1 rs2),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_divu (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (.DIVU rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 950) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 4 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = rv64_divu (s.getReg rs1) (s.getReg rs2) ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.DIVU rd rs1 rs2),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_bge (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BGE rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 950) (h2 : tgt < 950) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if ¬ (s.getReg rs1).slt (s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.BGE rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp

lemma run_blt (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BLT rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 950) (h2 : tgt < 950) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if (s.getReg rs1).slt (s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.BLT rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp

lemma run_bgeu (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BGEU rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 950) (h2 : tgt < 950) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if ¬ (s.getReg rs1).ult (s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.BGEU rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp

lemma run_bltu (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BLTU rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 950) (h2 : tgt < 950) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if (s.getReg rs1).ult (s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.BLTU rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp

lemma run_jal0 (regs : MemoryRegions) {s : State} {idx tgt : Nat}
    (hm : instrMatches idx (.JAL .x0 (off21 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 950) (h2 : tgt < 950) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf tgt ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.JAL .x0 (off21 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · simp only [execInstrBr, MachineState.setPC, hpc, pcOf_add_off21 idx tgt h1 h2]
  · intro r; cases r <;> simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]

end Primitives

/-- Outcome of executing `Ge6..Div` (starting from `pcOf c.idxGe6` with `x28 = 4*nu`, `dout = d2 - 4*nu`,
`x29 = d2 - 5*nu ≥ nu`, shared by BOTH main loop (+5 cyc) and `R0` (+9 cyc)!). -/
def Ge6Result (regs : MemoryRegions) (roleA isPos : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop :=
  let c := stateCfg roleA isPos
  (∃ q tc s',
    GuardedRunsLE regs image s s' tc tc ∧
    ExitInv roleA u outBase s' ∧
    u.norm ≤ (v.subMul (c.sgn * q) u).norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    ((q = 3  ∧ tc = 11 ∧ 6  * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 4  ∧ tc = 8  ∧ 7  * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 5  ∧ tc = 9  ∧ 9  * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 6  ∧ tc = 12 ∧ 11 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 7  ∧ tc = 15 ∧ 13 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 8  ∧ tc = 15 ∧ 15 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 9  ∧ tc = 18 ∧ 17 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 10 ∧ tc = 18 ∧ 19 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 11 ∧ tc = 20 ∧ 21 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 12 ∧ tc = 21 ∧ 23 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 13 ∧ tc = 22 ∧ 25 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 14 ∧ tc = 27 ∧ 27 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (14 ≤ q ∧ tc = 24 ∧ 28 * u.norm ≤ c.sgn * (2 * u.dot v))))
  ∨
  (∃ (q : Int) (nextPos : Bool) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧
    LoopInv (!roleA) nextPos (v.subMul (c.sgn * q) u) u outBase s' ∧
    (v.subMul (c.sgn * q) u).norm < u.norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    (if nextPos == isPos then 0 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))
     else c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) < 0) ∧
    (q = 3 → 6 * u.norm ≤ c.sgn * (2 * u.dot v) ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∧
    (4 ≤ q → 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∧
    ((q = 3  ∧ nextPos = isPos  ∧ tc = 10) ∨
     (q = 4  ∧ nextPos = !isPos ∧ tc = 12) ∨
     (q = 4  ∧ nextPos = isPos  ∧ tc = 14) ∨
     (q = 5  ∧ nextPos = !isPos ∧ tc = 14) ∨
     (q = 5  ∧ nextPos = isPos  ∧ tc = 16) ∨
     (q = 6  ∧ nextPos = isPos  ∧ tc = 16) ∨
     (q = 6  ∧ nextPos = !isPos ∧ tc = 18) ∨
     (q = 7  ∧ nextPos = !isPos ∧ tc = 21) ∨
     (q = 7  ∧ nextPos = isPos  ∧ tc = 21) ∨
     (q = 8  ∧ nextPos = !isPos ∧ tc = 18) ∨
     (q = 8  ∧ nextPos = isPos  ∧ tc = 20) ∨
     (q = 9  ∧ nextPos = !isPos ∧ tc = 24) ∨
     (q = 9  ∧ nextPos = isPos  ∧ tc = 24) ∨
     (q = 10 ∧ nextPos = isPos  ∧ tc = 22) ∨
     (q = 10 ∧ nextPos = !isPos ∧ tc = 24) ∨
     (q = 11 ∧ nextPos = !isPos ∧ tc = 27) ∨
     (q = 11 ∧ nextPos = isPos  ∧ tc = 27) ∨
     (q = 12 ∧ nextPos = !isPos ∧ tc = 26) ∨
     (q = 12 ∧ nextPos = isPos  ∧ tc = 28) ∨
     (q = 13 ∧ nextPos = !isPos ∧ tc = 28) ∨
     (q = 13 ∧ nextPos = isPos  ∧ tc = 28) ∨
     (q = 14 ∧ nextPos = !isPos ∧ tc = 26) ∨
     (q = 14 ∧ nextPos = isPos  ∧ tc = 30) ∨
     (15 ≤ q ∧ nextPos = !isPos ∧ tc = 30) ∨
     (15 ≤ q ∧ nextPos = isPos  ∧ tc = 30)))

/-- Finalize `blt x0, dout, idxAlt; sub dout, x0, dout; jal idxSame` (1 cyc alt / 3 cyc same).
Here `dout` holds `-d2' = -(c.sgn * (2 * u.dot v'))`. -/
lemma finish_sign_tail {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2}
    {q : Int} {outBase idx : Nat} {s : State}
    (h1 : idx < 940)
    (hm0 : instrMatches idx (.BLT .x0 (stateCfg roleA isPos).doutReg
        (off13 idx (stateCfg roleA isPos).idxAlt)) = true)
    (hm1 : instrMatches (idx + 1) (.SUB (stateCfg roleA isPos).doutReg .x0
        (stateCfg roleA isPos).doutReg) = true)
    (hm2 : instrMatches (idx + 2) (.JAL .x0
        (off21 (idx + 2) (stateCfg roleA isPos).idxSame)) = true)
    (hpc : s.pc = pcOf idx)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv' : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack (v.subMul ((stateCfg roleA isPos).sgn * q) u)))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv' : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm)
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 (-((stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)))))
    (hb : |2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)| < 2^62) :
    (0 < -((stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u))) →
      ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
        LoopInv (!roleA) (!isPos) (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') ∧
    (¬ 0 < -((stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u))) →
      ∃ s', GuardedRunsLE regs image s s' 3 3 ∧
        LoopInv (!roleA) isPos (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') := by
  set c := stateCfg roleA isPos
  set v' := v.subMul (c.sgn * q) u
  set negd := -(c.sgn * (2 * u.dot v'))
  have hlt_alt : c.idxAlt < 950 := by cases roleA <;> cases isPos <;> decide
  have hlt_same : c.idxSame < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnegd_b : -(2^63 : Int) ≤ negd ∧ negd < 2^63 := by
    have h62 : (2^62 : Int) < 2^63 := by norm_num
    have h1 : |negd| = |2 * u.dot v'| := by
      dsimp only [negd]
      rw [abs_neg, abs_mul, show |c.sgn| = 1 by cases roleA <;> cases isPos <;> decide, one_mul]
    have h2 := abs_lt.mp (h1.symm ▸ hb)
    constructor <;> linarith
  have hslt_iff : (s.getReg .x0).slt (s.getReg c.doutReg) = true ↔ 0 < negd := by
    rw [show s.getReg .x0 = BitVec.ofInt 64 0 from rfl, hdout]
    exact ofInt_slt_iff (by norm_num) (by norm_num) hnegd_b.1 hnegd_b.2
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  obtain ⟨s1, r1, pc1, reg1⟩ := run_blt regs hm0 hpc (by omega) hlt_alt
  constructor
  · intro hpos
    have hbr : (s.getReg .x0).slt (s.getReg c.doutReg) = true := hslt_iff.mpr hpos
    simp only [hbr, ↓reduceIte] at pc1
    refine ⟨s1, r1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc1]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg1]; exact ha1
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hv'
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hu
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hnv'
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hnu
    · rw [reg1]
      have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
      have hreg_eq : (stateCfg (!roleA) (!isPos)).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_alt, hcomm, hdout]; congr 1; ring
  · intro hnpos
    have hbr : ¬ (s.getReg .x0).slt (s.getReg c.doutReg) = true := by rw [hslt_iff]; exact hnpos
    simp only [hbr, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hd2, reg2⟩ := run_sub regs hm1 pc1 (by omega) hdnz
    obtain ⟨s3, r3, pc3, reg3⟩ := run_jal0 regs hm2 pc2 (by omega) hlt_same
    have hne_a1 : .x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    refine ⟨s3, (r1.thenDo r2).thenDo r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc3]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg3, reg2 _ hne_a1, reg1]; exact ha1
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hu)
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnu)
    · rw [reg3]
      have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
      have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_same, hcomm, hd2, show s1.getReg .x0 = 0#64 from rfl, reg1, hdout, ofInt_neg]
      congr 1; ring

/-- Finalize `bge dout, x0, idxSame; sub dout, x0, dout; jal idxAlt` (1 cyc same / 3 cyc alt).
Here `dout` holds `+d2' = c.sgn * (2 * u.dot v')`. -/
lemma finish_sign_tail_same_first {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2}
    {q : Int} {outBase idx : Nat} {s : State}
    (h1 : idx < 940)
    (hm0 : instrMatches idx (.BGE (stateCfg roleA isPos).doutReg .x0
        (off13 idx (stateCfg roleA isPos).idxSame)) = true)
    (hm1 : instrMatches (idx + 1) (.SUB (stateCfg roleA isPos).doutReg .x0
        (stateCfg roleA isPos).doutReg) = true)
    (hm2 : instrMatches (idx + 2) (.JAL .x0
        (off21 (idx + 2) (stateCfg roleA isPos).idxAlt)) = true)
    (hpc : s.pc = pcOf idx)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv' : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack (v.subMul ((stateCfg roleA isPos).sgn * q) u)))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv' : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm)
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u))))
    (hb : |2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)| < 2^62) :
    (0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)) →
      ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
        LoopInv (!roleA) isPos (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') ∧
    ((stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)) < 0 →
      ∃ s', GuardedRunsLE regs image s s' 3 3 ∧
        LoopInv (!roleA) (!isPos) (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') := by
  set c := stateCfg roleA isPos
  set v' := v.subMul (c.sgn * q) u
  set posd := c.sgn * (2 * u.dot v')
  have hlt_alt : c.idxAlt < 950 := by cases roleA <;> cases isPos <;> decide
  have hlt_same : c.idxSame < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hposd_b : -(2^63 : Int) ≤ posd ∧ posd < 2^63 := by
    have h62 : (2^62 : Int) < 2^63 := by norm_num
    have h1 : |posd| = |2 * u.dot v'| := by
      dsimp only [posd]
      rw [abs_mul, show |c.sgn| = 1 by cases roleA <;> cases isPos <;> decide, one_mul]
    have h2 := abs_lt.mp (h1.symm ▸ hb)
    constructor <;> linarith
  have hslt_iff : (s.getReg c.doutReg).slt (s.getReg .x0) = true ↔ posd < 0 := by
    rw [show s.getReg .x0 = BitVec.ofInt 64 0 from rfl, hdout]
    exact ofInt_slt_iff hposd_b.1 hposd_b.2 (by norm_num) (by norm_num)
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bge regs hm0 hpc (by omega) hlt_same
  constructor
  · intro hnn
    have hbr : ¬ (s.getReg c.doutReg).slt (s.getReg .x0) = true := by rw [hslt_iff]; omega
    simp only [hbr, not_false_eq_true, ↓reduceIte] at pc1
    refine ⟨s1, r1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc1]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg1]; exact ha1
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hv'
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hu
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hnv'
    · rw [reg1]; cases roleA <;> cases isPos <;> exact hnu
    · rw [reg1]
      have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
      have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_same, hcomm, hdout]
  · intro hlt0
    have hbr : (s.getReg c.doutReg).slt (s.getReg .x0) = true := hslt_iff.mpr hlt0
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hd2, reg2⟩ := run_sub regs hm1 pc1 (by omega) hdnz
    obtain ⟨s3, r3, pc3, reg3⟩ := run_jal0 regs hm2 pc2 (by omega) hlt_alt
    have hne_a1 : .x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    refine ⟨s3, (r1.thenDo r2).thenDo r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc3]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg3, reg2 _ hne_a1, reg1]; exact ha1
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hu)
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnu)
    · rw [reg3]
      have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
      have hreg_eq : (stateCfg (!roleA) (!isPos)).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_alt, hcomm, hd2, show s1.getReg .x0 = 0#64 from rfl, reg1, hdout, ofInt_neg]
      congr 1; ring

/-- Finalize branch-before-sub tail (3 cyc alt / 3 cyc same — used by `q = 7, 9, 11, 13, div`!):
`bge rA, rB, idx+3; sub dout, rB, rA; jal idxAlt; sub dout, rA, rB; jal idxSame`
where `valA - valB = c.sgn * (2 * u.dot v')`. -/
lemma finish_branch_before_sub {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2}
    {q valA valB : Int} {rA rB : Reg} {outBase idx : Nat} {s : State}
    (h1 : idx < 940)
    (hm0 : instrMatches idx (.BGE rA rB (off13 idx (idx + 3))) = true)
    (hm1 : instrMatches (idx + 1) (.SUB (stateCfg roleA isPos).doutReg rB rA) = true)
    (hm2 : instrMatches (idx + 2) (.JAL .x0 (off21 (idx + 2) (stateCfg roleA isPos).idxAlt)) = true)
    (hm3 : instrMatches (idx + 3) (.SUB (stateCfg roleA isPos).doutReg rA rB) = true)
    (hm4 : instrMatches (idx + 4) (.JAL .x0 (off21 (idx + 4) (stateCfg roleA isPos).idxSame)) = true)
    (hpc : s.pc = pcOf idx)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv' : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack (v.subMul ((stateCfg roleA isPos).sgn * q) u)))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv' : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm)
    (hrA : s.getReg rA = BitVec.ofInt 64 valA)
    (hrB : s.getReg rB = BitVec.ofInt 64 valB)
    (hvalA : -(2^63 : Int) ≤ valA ∧ valA < 2^63)
    (hvalB : -(2^63 : Int) ≤ valB ∧ valB < 2^63)
    (hdiff : valA - valB = (stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u))) :
    (0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)) →
      ∃ s', GuardedRunsLE regs image s s' 3 3 ∧
        LoopInv (!roleA) isPos (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') ∧
    ((stateCfg roleA isPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u)) < 0 →
      ∃ s', GuardedRunsLE regs image s s' 3 3 ∧
        LoopInv (!roleA) (!isPos) (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') := by
  set c := stateCfg roleA isPos
  set v' := v.subMul (c.sgn * q) u
  have hlt_alt : c.idxAlt < 950 := by cases roleA <;> cases isPos <;> decide
  have hlt_same : c.idxSame < 950 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hne_a1 : .x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hslt_iff : (s.getReg rA).slt (s.getReg rB) = true ↔ valA < valB := by
    rw [hrA, hrB]; exact ofInt_slt_iff hvalA.1 hvalA.2 hvalB.1 hvalB.2
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bge regs hm0 hpc (by omega) (by omega)
  constructor
  · intro hnn
    have hbr : ¬ (s.getReg rA).slt (s.getReg rB) = true := by rw [hslt_iff]; omega
    simp only [hbr, not_false_eq_true, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hd2, reg2⟩ := run_sub regs hm3 pc1 (by omega) hdnz
    obtain ⟨s3, r3, pc3, reg3⟩ := run_jal0 regs hm4 pc2 (by omega) hlt_same
    refine ⟨s3, (r1.thenDo r2).thenDo r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc3]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg3, reg2 _ hne_a1, reg1]; exact ha1
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hu)
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnu)
    · rw [reg3]
      have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
      have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_same, hcomm, hd2, reg1, reg1, hrA, hrB, ofInt_sub, hdiff]
  · intro hlt0
    have hbr : (s.getReg rA).slt (s.getReg rB) = true := hslt_iff.mpr (by omega)
    simp only [hbr, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hd2, reg2⟩ := run_sub regs hm1 pc1 (by omega) hdnz
    obtain ⟨s3, r3, pc3, reg3⟩ := run_jal0 regs hm2 pc2 (by omega) hlt_alt
    refine ⟨s3, (r1.thenDo r2).thenDo r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc3]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg3, reg2 _ hne_a1, reg1]; exact ha1
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hu)
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnu)
    · rw [reg3]
      have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by cases roleA <;> cases isPos <;> decide
      have hreg_eq : (stateCfg (!roleA) (!isPos)).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_alt, hcomm, hd2, reg1, reg1, hrB, hrA, ofInt_sub]
      congr 1; linarith

/-- Finalize speculative `bltu nv, nu, tgt; jal idxExitU` (1 cyc continue / 2 cyc exitU — used by `q = 3a, 3s, 14a`!). -/
lemma finish_spec_bltu {regs : MemoryRegions} {roleA isPos nextPos : Bool} {u v : Vec2}
    {q : Int} {outBase idx : Nat} {s : State}
    (h1 : idx < 940)
    (hm0 : instrMatches idx (.BLTU (stateCfg roleA isPos).nvReg (stateCfg roleA isPos).nuReg
        (off13 idx (if nextPos == isPos then (stateCfg roleA isPos).idxSame else (stateCfg roleA isPos).idxAlt))) = true)
    (hm1 : instrMatches (idx + 1) (.JAL .x0 (off21 (idx + 1) (stateCfg roleA isPos).idxExitU)) = true)
    (hpc : s.pc = pcOf idx)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv' : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack (v.subMul ((stateCfg roleA isPos).sgn * q) u)))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv' : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm)
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg (!roleA) nextPos).sgn * (2 * u.dot (v.subMul ((stateCfg roleA isPos).sgn * q) u))))
    (hnu_lt : u.norm < 2^35) (hnv'_lt : (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm < 2^35) :
    ((v.subMul ((stateCfg roleA isPos).sgn * q) u).norm < u.norm →
      ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
        LoopInv (!roleA) nextPos (v.subMul ((stateCfg roleA isPos).sgn * q) u) u outBase s') ∧
    (u.norm ≤ (v.subMul ((stateCfg roleA isPos).sgn * q) u).norm →
      ∃ s', GuardedRunsLE regs image s s' 2 2 ∧
        ExitInv roleA u outBase s') := by
  set c := stateCfg roleA isPos
  set v' := v.subMul (c.sgn * q) u
  set tgt := if nextPos == isPos then c.idxSame else c.idxAlt
  have htgt_lt : tgt < 950 := by cases roleA <;> cases isPos <;> cases nextPos <;> decide
  have hexu_lt : c.idxExitU < 950 := by cases roleA <;> cases isPos <;> decide
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s.getReg c.nvReg).ult (s.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hnv', hnu]
    exact ofInt_ult_iff v'.norm_nonneg (by linarith) u.norm_nonneg (by linarith)
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bltu regs hm0 hpc (by omega) htgt_lt
  constructor
  · intro hlt
    have hbr : (s.getReg c.nvReg).ult (s.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hbr, ↓reduceIte] at pc1
    refine ⟨s1, r1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc1]; congr 1; cases roleA <;> cases isPos <;> cases nextPos <;> rfl
    · rw [reg1]; exact ha1
    · rw [reg1]; cases roleA <;> cases isPos <;> cases nextPos <;> exact hv'
    · rw [reg1]; cases roleA <;> cases isPos <;> cases nextPos <;> exact hu
    · rw [reg1]; cases roleA <;> cases isPos <;> cases nextPos <;> exact hnv'
    · rw [reg1]; cases roleA <;> cases isPos <;> cases nextPos <;> exact hnu
    · rw [reg1]
      have hreg_eq : (stateCfg (!roleA) nextPos).dinReg = c.doutReg := by
        cases roleA <;> cases isPos <;> cases nextPos <;> rfl
      rw [hreg_eq, hcomm, hdout]
  · intro hge
    have hbr : ¬ (s.getReg c.nvReg).ult (s.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hbr, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, reg2⟩ := run_jal0 regs hm1 pc1 (by omega) hexu_lt
    refine ⟨s2, r1.thenDo r2, ?_, ?_, ?_⟩
    · rw [pc2]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg2, reg1]; exact ha1
    · rw [reg2, reg1]; cases roleA <;> cases isPos <;> exact hu

end HermiteSVP.Fast209
