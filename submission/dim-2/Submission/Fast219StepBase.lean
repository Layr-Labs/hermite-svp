import Submission.Fast219Code
import Submission.Fast219Input
import Submission.Fast219Potential

namespace HermiteSVP.Fast219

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

lemma pcOf_add4 (idx : Nat) (_h : idx < 700) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pcOf, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

lemma off13_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 700) (h2 : toIdx < 700) :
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

lemma off21_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 700) (h2 : toIdx < 700) :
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

lemma pcOf_add_off13 (fromIdx toIdx : Nat) (h1 : fromIdx < 700) (h2 : toIdx < 700) :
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

lemma pcOf_add_off21 (fromIdx toIdx : Nat) (h1 : fromIdx < 700) (h2 : toIdx < 700) :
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
  idxG3    : Nat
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

def StateCfg.idxGe7 (c : StateCfg) : Nat := c.idxGe6 + 12
def StateCfg.idxQ5 (c : StateCfg) : Nat := c.idxGe6 + 26
def StateCfg.idxGe11 (c : StateCfg) : Nat := c.idxGe6 + 38
def StateCfg.idxGe13 (c : StateCfg) : Nat := c.idxGe6 + 53
def StateCfg.idxGe15 (c : StateCfg) : Nat := c.idxGe6 + 68
def StateCfg.idxQ9 (c : StateCfg) : Nat := c.idxGe6 + 80
def StateCfg.idxDiv (c : StateCfg) : Nat := c.idxGe6 + 92

def cfgApos : StateCfg := ⟨true,  true,  125, 137, 227, 206, 214, 194, 148⟩
def cfgBneg : StateCfg := ⟨false, false, 148, 114, 333, 214, 206, 171, 125⟩
def cfgAneg : StateCfg := ⟨true,  false, 171, 183, 439, 206, 214, 148, 194⟩
def cfgBpos : StateCfg := ⟨false, true,  194, 160, 545, 214, 206, 125, 171⟩

def stateCfg (roleA isPos : Bool) : StateCfg :=
  match roleA, isPos with
  | true,  true  => cfgApos
  | true,  false => cfgAneg
  | false, true  => cfgBpos
  | false, false => cfgBneg

def mainInstrs (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 0,  .SLLI .x28 c.nuReg 2),
    (m + 1,  .SUB  c.doutReg c.dinReg .x28),
    (m + 2,  .BGE  c.doutReg c.nuReg (off13 (m + 2) c.idxG3)),
    (m + 3,  .ADD  .x29 c.doutReg c.nuReg),
    (m + 4,  .BGE  .x0 .x29 (off13 (m + 4) c.idxExitU)),
    (m + 5,  .ADD  .x29 c.dinReg c.doutReg),
    (m + 6,  .SUB  c.nvReg c.nvReg .x29),
    (m + 7,  .BGEU c.nvReg c.nuReg (off13 (m + 7) c.idxExitU)),
    (m + 8,  .SLLI .x29 c.uReg 1),
    (m + 9,  c.vop c.vReg c.vReg .x29),
    (m + 10, .BLT  .x0 c.doutReg (off13 (m + 10) c.idxSame)),
    (m + 11, .JAL  .x0 (off21 (m + 11) c.idxExitV)) ]

def g3Part (c : StateCfg) : List (Nat × Instr) :=
  let g3 := c.idxG3
  [ (g3 + 0,  .SLLI .x29 c.nuReg 1),
    (g3 + 1,  .BGE  c.doutReg .x29 (off13 (g3 + 1) c.idxGe6)),
    (g3 + 2,  .ADD  .x28 c.doutReg c.nuReg),
    (g3 + 3,  .SUB  c.doutReg .x29 c.doutReg),
    (g3 + 4,  .SLLI .x29 .x28 1),
    (g3 + 5,  .ADD  .x29 .x29 .x28),
    (g3 + 6,  .SUB  c.nvReg c.nvReg .x29),
    (g3 + 7,  .BGEU c.nvReg c.nuReg (off13 (g3 + 7) c.idxExitU)),
    (g3 + 8,  .SLLI .x29 c.uReg 1),
    (g3 + 9,  .ADD  .x29 .x29 c.uReg),
    (g3 + 10, c.vop c.vReg c.vReg .x29) ]

def ge6Part (c : StateCfg) : List (Nat × Instr) :=
  let g6 := c.idxGe6
  [ (g6 + 0,  .ADD  .x30 .x29 c.nuReg),
    (g6 + 1,  .BGE  c.doutReg .x30 (off13 (g6 + 1) c.idxGe7)),
    (g6 + 2,  .ADD  .x28 c.doutReg c.nuReg),
    (g6 + 3,  .SUB  c.doutReg c.doutReg .x29),
    (g6 + 4,  .SLLI .x29 .x28 1),
    (g6 + 5,  .ADD  .x29 .x29 .x28),
    (g6 + 6,  .SUB  c.nvReg c.nvReg .x29),
    (g6 + 7,  .BGEU c.nvReg c.nuReg (off13 (g6 + 7) c.idxExitU)),
    (g6 + 8,  .SLLI .x29 c.uReg 1),
    (g6 + 9,  .ADD  .x29 .x29 c.uReg),
    (g6 + 10, c.vop c.vReg c.vReg .x29),
    (g6 + 11, .JAL  .x0 (off21 (g6 + 11) c.idxSame)) ]

def ge7Part (c : StateCfg) : List (Nat × Instr) :=
  let g7 := c.idxGe7
  [ (g7 + 0,  .ADD  .x31 .x28 .x30),
    (g7 + 1,  .BGE  c.doutReg .x31 (off13 (g7 + 1) c.idxGe11)),
    (g7 + 2,  .SUB  c.doutReg c.doutReg .x28),
    (g7 + 3,  .BGE  c.doutReg c.nuReg (off13 (g7 + 3) c.idxQ5)),
    (g7 + 4,  .SUB  c.doutReg .x0 c.doutReg),
    (g7 + 5,  .SUB  .x28 c.dinReg c.doutReg),
    (g7 + 6,  .SLLI .x28 .x28 1),
    (g7 + 7,  .SUB  c.nvReg c.nvReg .x28),
    (g7 + 8,  .BGEU c.nvReg c.nuReg (off13 (g7 + 8) c.idxExitU)),
    (g7 + 9,  .SLLI .x28 c.uReg 2),
    (g7 + 10, c.vop c.vReg c.vReg .x28),
    (g7 + 11, .BLT  .x0 c.doutReg (off13 (g7 + 11) c.idxAlt)),
    (g7 + 12, .SUB  c.doutReg .x0 c.doutReg),
    (g7 + 13, .JAL  .x0 (off21 (g7 + 13) c.idxSame)) ]

def q5Part (c : StateCfg) : List (Nat × Instr) :=
  let q5 := c.idxQ5
  [ (q5 + 0,  .ADD  .x28 c.doutReg .x30),
    (q5 + 1,  .SUB  c.doutReg .x29 c.doutReg),
    (q5 + 2,  .SLLI .x29 .x28 2),
    (q5 + 3,  .ADD  .x29 .x29 .x28),
    (q5 + 4,  .SUB  c.nvReg c.nvReg .x29),
    (q5 + 5,  .BGEU c.nvReg c.nuReg (off13 (q5 + 5) c.idxExitU)),
    (q5 + 6,  .SLLI .x29 c.uReg 2),
    (q5 + 7,  .ADD  .x29 .x29 c.uReg),
    (q5 + 8,  c.vop c.vReg c.vReg .x29),
    (q5 + 9,  .BLT  .x0 c.doutReg (off13 (q5 + 9) c.idxAlt)),
    (q5 + 10, .SUB  c.doutReg .x0 c.doutReg),
    (q5 + 11, .JAL  .x0 (off21 (q5 + 11) c.idxSame)) ]

def ge11Part (c : StateCfg) : List (Nat × Instr) :=
  let g11 := c.idxGe11
  [ (g11 + 0,  .SLLI .x18 .x28 1),
    (g11 + 1,  .SUB  c.doutReg c.doutReg .x18),
    (g11 + 2,  .BGE  c.doutReg c.nuReg (off13 (g11 + 2) c.idxGe13)),
    (g11 + 3,  .ADD  .x28 c.dinReg c.doutReg),
    (g11 + 4,  .SLLI .x29 .x28 1),
    (g11 + 5,  .ADD  .x29 .x29 .x28),
    (g11 + 6,  .SUB  c.nvReg c.nvReg .x29),
    (g11 + 7,  .BGEU c.nvReg c.nuReg (off13 (g11 + 7) c.idxExitU)),
    (g11 + 8,  .SLLI .x28 c.uReg 1),
    (g11 + 9,  .SLLI .x29 c.uReg 2),
    (g11 + 10, .ADD  .x29 .x29 .x28),
    (g11 + 11, c.vop c.vReg c.vReg .x29),
    (g11 + 12, .BGE  c.doutReg .x0 (off13 (g11 + 12) c.idxSame)),
    (g11 + 13, .SUB  c.doutReg .x0 c.doutReg),
    (g11 + 14, .JAL  .x0 (off21 (g11 + 14) c.idxAlt)) ]

def ge13Part (c : StateCfg) : List (Nat × Instr) :=
  let g13 := c.idxGe13
  [ (g13 + 0,  .BGE  c.doutReg .x31 (off13 (g13 + 0) c.idxDiv)),
    (g13 + 1,  .BGE  c.doutReg .x30 (off13 (g13 + 1) c.idxGe15)),
    (g13 + 2,  .ADD  .x28 c.doutReg .x28),
    (g13 + 3,  .ADD  .x28 .x28 c.nuReg),
    (g13 + 4,  .SUB  c.doutReg .x29 c.doutReg),
    (g13 + 5,  .SLLI .x29 .x28 3),
    (g13 + 6,  .SUB  .x29 .x29 .x28),
    (g13 + 7,  .SUB  c.nvReg c.nvReg .x29),
    (g13 + 8,  .BGEU c.nvReg c.nuReg (off13 (g13 + 8) c.idxExitU)),
    (g13 + 9,  .SLLI .x29 c.uReg 3),
    (g13 + 10, .SUB  .x29 .x29 c.uReg),
    (g13 + 11, c.vop c.vReg c.vReg .x29),
    (g13 + 12, .BLT  .x0 c.doutReg (off13 (g13 + 12) c.idxAlt)),
    (g13 + 13, .SUB  c.doutReg .x0 c.doutReg),
    (g13 + 14, .JAL  .x0 (off21 (g13 + 14) c.idxSame)) ]

def ge15Part (c : StateCfg) : List (Nat × Instr) :=
  let g15 := c.idxGe15
  [ (g15 + 0,  .SUB  c.doutReg c.doutReg .x28),
    (g15 + 1,  .BGE  c.doutReg c.nuReg (off13 (g15 + 1) c.idxQ9)),
    (g15 + 2,  .SUB  c.doutReg .x0 c.doutReg),
    (g15 + 3,  .SUB  .x28 c.dinReg c.doutReg),
    (g15 + 4,  .SLLI .x28 .x28 2),
    (g15 + 5,  .SUB  c.nvReg c.nvReg .x28),
    (g15 + 6,  .BGEU c.nvReg c.nuReg (off13 (g15 + 6) c.idxExitU)),
    (g15 + 7,  .SLLI .x28 c.uReg 3),
    (g15 + 8,  c.vop c.vReg c.vReg .x28),
    (g15 + 9,  .BLT  .x0 c.doutReg (off13 (g15 + 9) c.idxAlt)),
    (g15 + 10, .SUB  c.doutReg .x0 c.doutReg),
    (g15 + 11, .JAL  .x0 (off21 (g15 + 11) c.idxSame)) ]

def q9Part (c : StateCfg) : List (Nat × Instr) :=
  let q9 := c.idxQ9
  [ (q9 + 0,  .ADD  .x28 c.doutReg .x31),
    (q9 + 1,  .SUB  c.doutReg .x29 c.doutReg),
    (q9 + 2,  .SLLI .x29 .x28 3),
    (q9 + 3,  .ADD  .x29 .x29 .x28),
    (q9 + 4,  .SUB  c.nvReg c.nvReg .x29),
    (q9 + 5,  .BGEU c.nvReg c.nuReg (off13 (q9 + 5) c.idxExitU)),
    (q9 + 6,  .SLLI .x29 c.uReg 3),
    (q9 + 7,  .ADD  .x29 .x29 c.uReg),
    (q9 + 8,  c.vop c.vReg c.vReg .x29),
    (q9 + 9,  .BLT  .x0 c.doutReg (off13 (q9 + 9) c.idxAlt)),
    (q9 + 10, .SUB  c.doutReg .x0 c.doutReg),
    (q9 + 11, .JAL  .x0 (off21 (q9 + 11) c.idxSame)) ]

def divPart (c : StateCfg) : List (Nat × Instr) :=
  let dv := c.idxDiv
  [ (dv + 0,  .ADD  .x28 c.dinReg c.nuReg),
    (dv + 1,  .SRLI .x28 .x28 1),
    (dv + 2,  .DIVU .x28 .x28 c.nuReg),
    (dv + 3,  .MUL  .x29 .x28 c.nuReg),
    (dv + 4,  .SUB  c.doutReg c.dinReg .x29),
    (dv + 5,  .MUL  .x30 .x28 c.doutReg),
    (dv + 6,  .SUB  c.nvReg c.nvReg .x30),
    (dv + 7,  .BGEU c.nvReg c.nuReg (off13 (dv + 7) c.idxExitU)),
    (dv + 8,  .SUB  c.doutReg .x29 c.doutReg),
    (dv + 9,  .MUL  .x30 .x28 c.uReg),
    (dv + 10, c.vop c.vReg c.vReg .x30),
    (dv + 11, .BLT  .x0 c.doutReg (off13 (dv + 11) c.idxAlt)),
    (dv + 12, .SUB  c.doutReg .x0 c.doutReg),
    (dv + 13, .JAL  .x0 (off21 (dv + 13) c.idxSame)) ]

def instrMatches (idx : Nat) (ins : Instr) : Bool :=
  match codeGet idx >>= decodeInstruction with
  | some (.base i) => decide (i = ins)
  | _ => false

def checkList (l : List (Nat × Instr)) : Bool :=
  l.all (fun p => instrMatches p.1 p.2)

lemma fetch_of_instrMatches {s : State} {idx : Nat} {ins : Instr}
    (hm : instrMatches idx ins = true) (hpc : s.pc = pcOf idx) (hlt : idx < 700) :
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

theorem check_main (roleA isPos : Bool) : checkList (mainInstrs (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_g3 (roleA isPos : Bool) : checkList (g3Part (stateCfg roleA isPos)) = true := by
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
theorem check_ge15 (roleA isPos : Bool) : checkList (ge15Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide
theorem check_q9 (roleA isPos : Bool) : checkList (q9Part (stateCfg roleA isPos)) = true := by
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

/-- Exit invariant at `exit_A` (`idx = 206`) or `exit_B` (`idx = 214`). -/
structure ExitInv (isRoleA : Bool) (w : Vec2) (outBase : Nat) (s : State) : Prop where
  pc : s.pc = pcOf (if isRoleA then 206 else 214)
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
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 >>> sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.SRLI rd rs1 sh),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_add (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (.ADD rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 700) (hnz : rd ≠ .x0) :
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
    (h1 : idx < 700) (h2 : tgt < 700) :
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
    (h1 : idx < 700) (h2 : tgt < 700) :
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
    (h1 : idx < 700) (h2 : tgt < 700) :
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
    (h1 : idx < 700) (h2 : tgt < 700) :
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
    (h1 : idx < 700) (h2 : tgt < 700) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf tgt ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.JAL .x0 (off21 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · simp only [execInstrBr, MachineState.setPC, hpc, pcOf_add_off21 idx tgt h1 h2]
  · intro r; cases r <;> simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]

end Primitives

/-- Outcome of executing `G3..Div` (starting from `pcOf c.idxG3` with `x28 = 4*nu`, `dout = d2 - 4*nu ≥ nu`,
shared by BOTH main loop (+3 cyc) and `R0` (+7 cyc)!). -/
def G3Result (regs : MemoryRegions) (roleA isPos : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop :=
  let c := stateCfg roleA isPos
  (∃ q tc s',
    GuardedRunsLE regs image s s' tc tc ∧
    ExitInv roleA u outBase s' ∧
    u.norm ≤ (v.subMul (c.sgn * q) u).norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    ((q = 3 ∧ tc = 8  ∧ 5 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 3 ∧ tc = 10 ∧ 6 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 4 ∧ tc = 13 ∧ 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 5 ∧ tc = 14 ∧ 9 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 6 ∧ tc = 14 ∧ 11 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 7 ∧ tc = 18 ∧ 13 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 8 ∧ tc = 18 ∧ 15 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 9 ∧ tc = 19 ∧ 17 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (10 ≤ q ∧ tc = 23 ∧ (2 * q - 1) * u.norm ≤ c.sgn * (2 * u.dot v))))
  ∨
  (∃ (q : Int) (nextPos : Bool) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧
    LoopInv (!roleA) nextPos (v.subMul (c.sgn * q) u) u outBase s' ∧
    (v.subMul (c.sgn * q) u).norm < u.norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    (if nextPos == isPos then 0 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))
     else c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) < 0) ∧
    (q = 3 → 5 * u.norm ≤ c.sgn * (2 * u.dot v) ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∧
    (4 ≤ q → 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∧
    ((q = 3 ∧ nextPos = !isPos ∧ tc = 11) ∨
     (q = 3 ∧ nextPos = isPos  ∧ tc = 14) ∨
     (q = 4 ∧ nextPos = !isPos ∧ tc = 16) ∨
     (q = 4 ∧ nextPos = isPos  ∧ tc = 18) ∨
     (q = 5 ∧ nextPos = !isPos ∧ tc = 18) ∨
     (q = 5 ∧ nextPos = isPos  ∧ tc = 20) ∨
     (q = 6 ∧ nextPos = isPos  ∧ tc = 19) ∨
     (q = 6 ∧ nextPos = !isPos ∧ tc = 21) ∨
     (q = 7 ∧ nextPos = !isPos ∧ tc = 22) ∨
     (q = 7 ∧ nextPos = isPos  ∧ tc = 24) ∨
     (q = 8 ∧ nextPos = !isPos ∧ tc = 21) ∨
     (q = 8 ∧ nextPos = isPos  ∧ tc = 23) ∨
     (q = 9 ∧ nextPos = !isPos ∧ tc = 23) ∨
     (q = 9 ∧ nextPos = isPos  ∧ tc = 25) ∨
     (10 ≤ q ∧ nextPos = !isPos ∧ tc = 28) ∨
     (10 ≤ q ∧ nextPos = isPos  ∧ tc = 30)))

/-- Finalize `blt x0, dout, idxAlt; sub dout, x0, dout; jal idxSame` (1 cyc alt / 3 cyc same).
Here `dout` holds `-d2' = -(c.sgn * (2 * u.dot v'))`. -/
lemma finish_sign_tail {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2}
    {q : Int} {outBase idx : Nat} {s : State}
    (h1 : idx < 690)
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
  have hlt_alt : c.idxAlt < 700 := by cases roleA <;> cases isPos <;> decide
  have hlt_same : c.idxSame < 700 := by cases roleA <;> cases isPos <;> decide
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

/-- Finalize `bge dout, x0, idxSame; sub dout, x0, dout; jal idxAlt` (1 cyc same / 3 cyc alt — used by `q = 6`!).
Here `dout` holds `+d2' = c.sgn * (2 * u.dot v')`. -/
lemma finish_sign_tail_same_first {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2}
    {q : Int} {outBase idx : Nat} {s : State}
    (h1 : idx < 690)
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
  have hlt_alt : c.idxAlt < 700 := by cases roleA <;> cases isPos <;> decide
  have hlt_same : c.idxSame < 700 := by cases roleA <;> cases isPos <;> decide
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

/-! ### Cold leaf blocks: `step_div` (`q ≥ 10`), `step_q9` (`q = 9`), `step_ge15` (`q ∈ {8, 9}`) -/

/-- General `divu` fallback (`q ≥ 10`), entered at `pcOf c.idxDiv` with 10 cycles spent from `g3`. -/
theorem step_div {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 10 10)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxDiv)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 19 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set dv := c.idxDiv
  have hdv : dv < 650 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_div roleA isPos
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (instr_of_mem hc dv (.ADD .x28 c.dinReg c.nuReg) (by simp [divPart, c, dv])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_srli regs (instr_of_mem hc (dv + 1) (.SRLI .x28 .x28 1) (by simp [divPart, c, dv])) pc1 (by omega) (by decide)
  obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_divu regs (instr_of_mem hc (dv + 2) (.DIVU .x28 .x28 c.nuReg) (by simp [divPart, c, dv])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_mul regs (instr_of_mem hc (dv + 3) (.MUL .x29 .x28 c.nuReg) (by simp [divPart, c, dv])) pc3 (by omega) (by decide)
  obtain ⟨s5, r5, pc5, hdout_5, reg5⟩ := run_sub regs (instr_of_mem hc (dv + 4) (.SUB c.doutReg c.dinReg .x29) (by simp [divPart, c, dv])) pc4 (by omega) hdnz
  obtain ⟨s6, r6, pc6, hx30_6, reg6⟩ := run_mul regs (instr_of_mem hc (dv + 5) (.MUL .x30 .x28 c.doutReg) (by simp [divPart, c, dv])) pc5 (by omega) (by decide)
  obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (dv + 6) (.SUB c.nvReg c.nvReg .x30) (by simp [divPart, c, dv])) pc6 (by omega) hnvnz
  obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (dv + 7) (.BGEU c.nvReg c.nuReg (off13 (dv + 7) c.idxExitU)) (by simp [divPart, c, dv])) pc7 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ .x30 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set q := roundPos d2 u.norm
  set v' := v.subMul (c.sgn * q) u
  have heven : 2 ∣ d2 := ⟨c.sgn * u.dot v, by dsimp only [d2]; ring⟩
  have hq10 : 10 ≤ q := roundPos_ge (by linarith) heven (by omega)
  have hrem_abs : |d2 - 2 * q * u.norm| ≤ u.norm := roundPos_rem_bound (by linarith) heven (by omega)
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 2 * q * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq]
    exact hrem_abs
  have hnv'_eq : v'.norm = v.norm - q * (d2 - q * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by
    have h1 : 0 ≤ d2 - q * u.norm := by linarith [(abs_le.mp hrem_abs).1]
    have : 0 ≤ q * (d2 - q * u.norm) := mul_nonneg (by omega) h1
    linarith
  have h64 : (2^36 : Int) + 2^35 < 2^64 := by norm_num
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (d2 + u.norm) := by rw [hx28_1, hd2, hnu, ofInt_add]
  have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 ((d2 + u.norm) / 2) := by
    rw [hx28_2, hv28_1]; exact ofInt_srli1 (by linarith) (by linarith)
  have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 q := by
    rw [hx28_3, hv28_2, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu]
    exact ofInt_divu (by omega) (by omega) hnu1 (by linarith)
  have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by
    rw [hx29_4, hv28_3, reg3 _ hd_nu.1, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu, ofInt_mul]
  have hvdout_5 : s5.getReg c.doutReg = BitVec.ofInt 64 (d2 - q * u.norm) := by
    rw [hdout_5, reg4 _ hd_din.2.1, reg3 _ hd_din.1, reg2 _ hd_din.1, reg1 _ hd_din.1, hd2, hv29_4, ofInt_sub]
  have hv30_6 : s6.getReg .x30 = BitVec.ofInt 64 (q * (d2 - q * u.norm)) := by
    rw [hx30_6, reg5 _ hd_dout.1.symm, reg4 _ (by decide), hv28_3, hvdout_5, ofInt_mul]
  have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_7, reg6 _ hd_nv.2.2.1, reg5 _ hd_nv.2.2.2, reg4 _ hd_nv.2.1, reg3 _ hd_nv.1,
      reg2 _ hd_nv.1, reg1 _ hd_nv.1, hnv, hv30_6, ofInt_sub, hnv'_eq]
  have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg7 _ hd_nu.2.2.2.2, reg6 _ hd_nu.2.2.1, reg5 _ hd_nu.2.2.2.1, reg4 _ hd_nu.2.1,
      reg3 _ hd_nu.1, reg2 _ hd_nu.1, reg1 _ hd_nu.1, hnu]
  have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg7 _ hd_a1.2.2.2.2, reg6 _ hd_a1.2.2.1, reg5 _ hd_a1.2.2.2.1, reg4 _ hd_a1.2.1,
      reg3 _ hd_a1.1, reg2 _ hd_a1.1, reg1 _ hd_a1.1, ha1]
  have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg7 _ hd_u.2.2.2.2, reg6 _ hd_u.2.2.1, reg5 _ hd_u.2.2.2.1, reg4 _ hd_u.2.1,
      reg3 _ hd_u.1, reg2 _ hd_u.1, reg1 _ hd_u.1, hu]
  have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg7 _ hd_v.2.2.2.2, reg6 _ hd_v.2.2.1, reg5 _ hd_v.2.2.2.1, reg4 _ hd_v.2.1,
      reg3 _ hd_v.1, reg2 _ hd_v.1, reg1 _ hd_v.1, hv]
  have r08 : GuardedRunsLE regs image s0 s8 23 23 :=
    (rpre.thenDo (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken
      (by omega) (by omega)
  have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_7, hs7_nu]
    exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
    refine ⟨q, 23, s8, r08, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq10, rfl, ?_⟩)))))))⟩
    · refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
      · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
    · linarith [(abs_le.mp hrem_abs).1]
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
    obtain ⟨s9, r9, pc9, hdout_9, reg9⟩ := run_sub regs (instr_of_mem hc (dv + 8) (.SUB c.doutReg .x29 c.doutReg) (by simp [divPart, c, dv])) pc8 (by omega) hdnz
    obtain ⟨s10, r10, pc10, hx30_10, reg10⟩ := run_mul regs (instr_of_mem hc (dv + 9) (.MUL .x30 .x28 c.uReg) (by simp [divPart, c, dv])) pc9 (by omega) (by decide)
    obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (dv + 10) (c.vop c.vReg c.vReg .x30) (by simp [divPart, c, dv])) pc10 (by omega) hvnz
    have hvdout_9 : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [hdout_9, reg8, reg8, reg7 _ hd_dout.2.2.2, reg7 _ (by cases roleA <;> cases isPos <;> decide),
        reg6 _ (by decide), reg5 _ hd_dout.2.1.symm, hv29_4, reg6 _ hd_dout.2.2.1, hvdout_5,
        ofInt_sub, hd2'_eq]
      congr 1; ring
    have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.2.1, reg9 _ hd_a1.2.2.2.1, reg8, hs7_a1]
    have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.2.1, reg9 _ hd_u.2.2.2.1, reg8, hs7_u]
    have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.2.1, reg9 _ hd_nu.2.2.2.1, reg8, hs7_nu]
    have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.2.1, reg9 _ hd_nv.2.2.2, reg8, hvnv_7]
    have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.2.2.1, hvdout_9]
    have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg10 _ hd_v.2.2.1, reg9 _ hd_v.2.2.2.1, reg8, hs7_v]
      have hx30 : s10.getReg .x30 = BitVec.ofInt 64 (q * pack u) := by
        rw [hx30_10, reg9 _ hd_dout.1.symm, reg8, reg7 _ hd_nv.1.symm, reg6 _ (by decide),
          reg5 _ hd_dout.1.symm, reg4 _ (by decide), hv28_3, reg9 _ hd_u.2.2.2.1, reg8, hs7_u, ofInt_mul]
      rw [hv_11, hv10, hx30]; exact vop_pack c u v q
    have r011 : GuardedRunsLE regs image s0 s11 27 27 :=
      (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := q) (by omega)
      (instr_of_mem hc (dv + 11) (.BLT .x0 c.doutReg (off13 (dv + 11) c.idxAlt)) (by simp [divPart, c, dv]))
      (instr_of_mem hc (dv + 12) (.SUB c.doutReg .x0 c.doutReg) (by simp [divPart, c, dv]))
      (instr_of_mem hc (dv + 13) (.JAL .x0 (off21 (dv + 13) c.idxSame)) (by simp [divPart, c, dv]))
      pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s12, r12, hinv⟩ := halt hneg
      refine ⟨q, !isPos, 28, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq10, rfl, rfl⟩))))))))))))))⟩
    · obtain ⟨s12, r12, hinv⟩ := hsame hneg
      refine ⟨q, isPos, 30, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq10, rfl, rfl⟩))))))))))))))⟩

/-- `q = 9` block (`17*nu ≤ d2 < 19*nu`), entered at `pcOf c.idxQ9` with 13 cycles spent from `g3`. -/
theorem step_q9 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 13 13)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxQ9)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (7 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 16 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 17 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 19 * u.norm) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set q9 := c.idxQ9
  have hq9 : q9 < 680 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_q9 roleA isPos
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_add regs (instr_of_mem hc q9 (.ADD .x28 c.doutReg .x31) (by simp [q9Part, c, q9])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (instr_of_mem hc (q9 + 1) (.SUB c.doutReg .x29 c.doutReg) (by simp [q9Part, c, q9])) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, hx29_3, reg3⟩ := run_slli regs (instr_of_mem hc (q9 + 2) (.SLLI .x29 .x28 3) (by simp [q9Part, c, q9])) pc2 (by omega) (by decide)
  obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (instr_of_mem hc (q9 + 3) (.ADD .x29 .x29 .x28) (by simp [q9Part, c, q9])) pc3 (by omega) (by decide)
  obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (q9 + 4) (.SUB c.nvReg c.nvReg .x29) (by simp [q9Part, c, q9])) pc4 (by omega) hnvnz
  obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (instr_of_mem hc (q9 + 5) (.BGEU c.nvReg c.nuReg (off13 (q9 + 5) c.idxExitU)) (by simp [q9Part, c, q9])) pc5 (by omega) hexu
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  set v' := v.subMul (c.sgn * 9) u
  have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
  have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 18 * u.norm := by
    dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
    have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
    rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
    constructor <;> linarith
  have hnv'_eq : v'.norm = v.norm - 9 * (d2 - 9 * u.norm) := by
    dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
  have hnv'_le : v'.norm ≤ v.norm := by linarith
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (d2 - 9 * u.norm) := by
    rw [hx28_1, hdout, hx31, ofInt_add]; congr 1; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [hdout_2, reg1 _ (by decide), hx29, reg1 _ hd_dout.1, hdout, ofInt_sub, hd2'_eq]; congr 1; ring
  have hv29_3 : s3.getReg .x29 = BitVec.ofInt 64 (8 * (d2 - 9 * u.norm)) := by
    rw [hx29_3, reg2 _ hd_dout.1.symm, hv28_1, ofInt_slli]; congr 1; norm_num; ring
  have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (9 * (d2 - 9 * u.norm)) := by
    rw [hx29_4, hv29_3, reg3 _ (by decide), reg2 _ hd_dout.1.symm, hv28_1, ofInt_add]; congr 1; ring
  have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
    rw [hnv_5, reg4 _ hd_nv.2.1, reg3 _ hd_nv.2.1, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1, hnv, hv29_4, ofInt_sub, hnv'_eq]
  have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg5 _ hd_nu.2.2.2, reg4 _ hd_nu.2.1, reg3 _ hd_nu.2.1, reg2 _ hd_nu.2.2.1, reg1 _ hd_nu.1, hnu]
  have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
    rw [reg5 _ hd_a1.2.2.2, reg4 _ hd_a1.2.1, reg3 _ hd_a1.2.1, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1, ha1]
  have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
    rw [reg5 _ hd_u.2.2.2, reg4 _ hd_u.2.1, reg3 _ hd_u.2.1, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1, hu]
  have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
    rw [reg5 _ hd_v.2.2.2, reg4 _ hd_v.2.1, reg3 _ hd_v.2.1, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1, hv]
  have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
    rw [reg5 _ hd_dout.2.2, reg4 _ hd_dout.2.1, reg3 _ hd_dout.2.1, hvdout_2]
  have r06 : GuardedRunsLE regs image s0 s6 19 19 :=
    (rpre.thenDo (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).weaken (by omega) (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_5, hs5_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
    refine ⟨9, 19, s6, r06, ?_, hdone, hd2'_abs,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)))))))⟩
    refine ⟨?_, by rw [reg6]; exact hs5_a1, ?_⟩
    · rw [pc6]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u
  · right
    have hlt : v'.norm < u.norm := by omega
    have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hlt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
    obtain ⟨s7, r7, pc7, hx29_7, reg7⟩ := run_slli regs (instr_of_mem hc (q9 + 6) (.SLLI .x29 c.uReg 3) (by simp [q9Part, c, q9])) pc6 (by omega) (by decide)
    obtain ⟨s8, r8, pc8, hx29_8, reg8⟩ := run_add regs (instr_of_mem hc (q9 + 7) (.ADD .x29 .x29 c.uReg) (by simp [q9Part, c, q9])) pc7 (by omega) (by decide)
    obtain ⟨s9, r9, pc9, hv_9, reg9⟩ := run_vop regs (instr_of_mem hc (q9 + 8) (c.vop c.vReg c.vReg .x29) (by simp [q9Part, c, q9])) pc8 (by omega) hvnz
    have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_a1.2.1, reg7 _ hd_a1.2.1, reg6, hs5_a1]
    have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_u.2.1, reg7 _ hd_u.2.1, reg6, hs5_u]
    have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nu.2.1, reg7 _ hd_nu.2.1, reg6, hs5_nu]
    have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nv.2.1, reg7 _ hd_nv.2.1, reg6, hvnv_5]
    have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_dout.2.1, reg7 _ hd_dout.2.1, reg6, hs5_dout]
    have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv8 : s8.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg8 _ hd_v.2.1, reg7 _ hd_v.2.1, reg6, hs5_v]
      have hx29_v : s8.getReg .x29 = BitVec.ofInt 64 (9 * pack u) := by
        rw [hx29_8, hx29_7, reg7 _ hd_u.2.1, reg6, hs5_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
      rw [hv_9, hv8, hx29_v]; exact vop_pack c u v 9
    have r09 : GuardedRunsLE regs image s0 s9 22 22 :=
      (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 9) (by omega)
      (instr_of_mem hc (q9 + 9) (.BLT .x0 c.doutReg (off13 (q9 + 9) c.idxAlt)) (by simp [q9Part, c, q9]))
      (instr_of_mem hc (q9 + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [q9Part, c, q9]))
      (instr_of_mem hc (q9 + 11) (.JAL .x0 (off21 (q9 + 11) c.idxSame)) (by simp [q9Part, c, q9]))
      pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s10, r10, hinv⟩ := halt hneg
      refine ⟨9, !isPos, 23, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))))⟩
    · obtain ⟨s10, r10, hinv⟩ := hsame hneg
      refine ⟨9, isPos, 25, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
        by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))))⟩

/-- `ge15` block (`q = 8` or jump to `q = 9`), entered at `pcOf c.idxGe15` with 11 cycles spent from `g3`. -/
theorem step_ge15 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 11 11)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxGe15)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (2 * u.norm))
    (hx31 : s.getReg .x31 = BitVec.ofInt 64 (7 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 12 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 15 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 19 * u.norm) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g15 := c.idxGe15
  have hg15 : g15 < 680 := by cases roleA <;> cases isPos <;> decide
  have hq9 : c.idxQ9 < 700 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 700 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_ge15 roleA isPos
  obtain ⟨s1, r1, pc1, hdout_1, reg1⟩ := run_sub regs (instr_of_mem hc g15 (.SUB c.doutReg c.doutReg .x28) (by simp [ge15Part, c, g15])) hpc (by omega) hdnz
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g15 + 1) (.BGE c.doutReg c.nuReg (off13 (g15 + 1) c.idxQ9)) (by simp [ge15Part, c, g15])) pc1 (by omega) hq9
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hvdout_1 : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 16 * u.norm) := by
    rw [hdout_1, hdout, hx28, ofInt_sub]; congr 1; ring
  have hs1_nu : s1.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg1 _ hd_nu.2.1, hnu]
  have h63 : (20 : Int) * 2^35 < 2^63 := by norm_num
  have hslt_q9 : (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true ↔ d2 < 17 * u.norm := by
    rw [hvdout_1, hs1_nu, ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]; omega
  have r02 : GuardedRunsLE regs image s0 s2 13 13 :=
    (rpre.thenDo (r1.thenDo r2)).weaken (by omega) (by omega)
  by_cases hge17 : 17 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true := by rw [hslt_q9]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_q9 r02 pc2 (by rw [reg2, reg1 _ hd_a1.2.1]; exact ha1)
      (by rw [reg2, reg1 _ hd_u.2.1]; exact hu) (by rw [reg2, reg1 _ hd_v.2.1]; exact hv)
      (by rw [reg2]; exact hs1_nu) (by rw [reg2, reg1 _ hd_nv.2]; exact hnv)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hx29)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hx31)
      (by rw [reg2]; exact hvdout_1) hnu1 hnu_lt hnv_lt hge17 hd2_lt
  · have hlt17 : d2 < 17 * u.norm := by omega
    have hslt : (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true := hslt_q9.mpr hlt17
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hdout_3, reg3⟩ := run_sub regs (instr_of_mem hc (g15 + 2) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge15Part, c, g15])) pc2 (by omega) hdnz
    obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_sub regs (instr_of_mem hc (g15 + 3) (.SUB .x28 c.dinReg c.doutReg) (by simp [ge15Part, c, g15])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hx28_5, reg5⟩ := run_slli regs (instr_of_mem hc (g15 + 4) (.SLLI .x28 .x28 2) (by simp [ge15Part, c, g15])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hnv_6, reg6⟩ := run_sub regs (instr_of_mem hc (g15 + 5) (.SUB c.nvReg c.nvReg .x28) (by simp [ge15Part, c, g15])) pc5 (by omega) hnvnz
    obtain ⟨s7, r7, pc7, reg7⟩ := run_bgeu regs (instr_of_mem hc (g15 + 6) (.BGEU c.nvReg c.nuReg (off13 (g15 + 6) c.idxExitU)) (by simp [ge15Part, c, g15])) pc6 (by omega) hexu
    set v' := v.subMul (c.sgn * 8) u
    have hs : c.sgn = 1 ∨ c.sgn = -1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 16 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 8 * (d2 - 8 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; rcases hs with h | h <;> rw [h] <;> ring
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hvdout_3 : s3.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [hdout_3, show s2.getReg .x0 = 0#64 from rfl, reg2, hvdout_1, ofInt_neg, hd2'_eq]
    have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (2 * (d2 - 8 * u.norm)) := by
      rw [hx28_4, reg3 _ hd_din.2.1, reg2, reg1 _ hd_din.2.1, hd2, hvdout_3, hd2'_eq, ofInt_sub]; congr 1; ring
    have hv28_5 : s5.getReg .x28 = BitVec.ofInt 64 (8 * (d2 - 8 * u.norm)) := by
      rw [hx28_5, hv28_4, ofInt_slli]; congr 1; norm_num; ring
    have hvnv_6 : s6.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_6, reg5 _ hd_nv.1, reg4 _ hd_nv.1, reg3 _ hd_nv.2, reg2, reg1 _ hd_nv.2, hnv, hv28_5, ofInt_sub, hnv'_eq]
    have hs6_nu : s6.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg6 _ hd_nu.2.2, reg5 _ hd_nu.1, reg4 _ hd_nu.1, reg3 _ hd_nu.2.1, reg2, hs1_nu]
    have hs6_a1 : s6.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg6 _ hd_a1.2.2, reg5 _ hd_a1.1, reg4 _ hd_a1.1, reg3 _ hd_a1.2.1, reg2, reg1 _ hd_a1.2.1, ha1]
    have hs6_u : s6.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg6 _ hd_u.2.2, reg5 _ hd_u.1, reg4 _ hd_u.1, reg3 _ hd_u.2.1, reg2, reg1 _ hd_u.2.1, hu]
    have hs6_v : s6.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg6 _ hd_v.2.2, reg5 _ hd_v.1, reg4 _ hd_v.1, reg3 _ hd_v.2.1, reg2, reg1 _ hd_v.2.1, hv]
    have hs6_dout : s6.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg6 _ hd_dout.2, reg5 _ hd_dout.1, reg4 _ hd_dout.1, hvdout_3]
    have r07 : GuardedRunsLE regs image s0 s7 18 18 :=
      (r02.thenDo ((((r3.thenDo r4).thenDo r5).thenDo r6).thenDo r7)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_6, hs6_nu]; exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc7
      refine ⟨8, 18, s7, r07, ?_, hdone, hd2'_abs,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))))))⟩
      refine ⟨?_, by rw [reg7]; exact hs6_a1, ?_⟩
      · rw [pc7]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg7]; cases roleA <;> cases isPos <;> exact hs6_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s6.getReg c.nvReg).ult (s6.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc7
      obtain ⟨s8, r8, pc8, hx28_8, reg8⟩ := run_slli regs (instr_of_mem hc (g15 + 7) (.SLLI .x28 c.uReg 3) (by simp [ge15Part, c, g15])) pc7 (by omega) (by decide)
      obtain ⟨s9, r9, pc9, hv_9, reg9⟩ := run_vop regs (instr_of_mem hc (g15 + 8) (c.vop c.vReg c.vReg .x28) (by simp [ge15Part, c, g15])) pc8 (by omega) hvnz
      have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_a1.1, reg7, hs6_a1]
      have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_u.1, reg7, hs6_u]
      have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nu.1, reg7, hs6_nu]
      have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_nv.1, reg7, hvnv_6]
      have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [reg9 _ (by cases roleA <;> cases isPos <;> decide), reg8 _ hd_dout.1, reg7, hs6_dout]
      have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        rw [hv_9, reg8 _ hd_v.1, reg7, hs6_v, hx28_8, reg7, hs6_u, ofInt_slli,
          show ((2 ^ (3 : BitVec 6).toNat : Nat) : Int) = 8 by decide, mul_comm (pack u) 8]
        exact vop_pack c u v 8
      have r09 : GuardedRunsLE regs image s0 s9 20 20 :=
        ((r07.thenDo r8).thenDo r9).weaken (by omega) (by omega)
      have h62 : (2^35 : Int) < 2^62 := by norm_num
      obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 8) (by omega)
        (instr_of_mem hc (g15 + 9) (.BLT .x0 c.doutReg (off13 (g15 + 9) c.idxAlt)) (by simp [ge15Part, c, g15]))
        (instr_of_mem hc (g15 + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [ge15Part, c, g15]))
        (instr_of_mem hc (g15 + 11) (.JAL .x0 (off21 (g15 + 11) c.idxSame)) (by simp [ge15Part, c, g15]))
        pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
      by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
      · obtain ⟨s10, r10, hinv⟩ := halt hneg
        refine ⟨8, !isPos, 21, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))))⟩
      · obtain ⟨s10, r10, hinv⟩ := hsame hneg
        refine ⟨8, isPos, 23, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs,
          by cases isPos <;> simp <;> linarith, fun h => by omega, fun _ => by linarith,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))))))⟩

end HermiteSVP.Fast219
