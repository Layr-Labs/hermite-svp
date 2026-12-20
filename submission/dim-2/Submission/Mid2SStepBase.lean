import Submission.Mid2SCode
import Submission.Mid2SInput
import Submission.Mid2SPotential

namespace HermiteSVP.Mid2S

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

def pack (u : Vec2) : Int := u.x + u.y * (2^32 : Nat)

lemma pack_neg (v : Vec2) : pack (vecNeg v) = -pack v := by
  unfold pack vecNeg; ring

lemma pack_subMul (u v : Vec2) (q : Int) :
    BitVec.ofInt 64 (pack v) - BitVec.ofInt 64 (q * pack u) =
      BitVec.ofInt 64 (pack (v.subMul q u)) := by
  rw [ofInt_sub]; unfold pack Vec2.subMul; congr 1; ring

lemma pack_subMul_neg (u v : Vec2) (q : Int) :
    BitVec.ofInt 64 (q * pack u) - BitVec.ofInt 64 (pack v) =
      BitVec.ofInt 64 (pack (vecNeg (v.subMul q u))) := by
  rw [ofInt_sub]; unfold pack vecNeg Vec2.subMul; congr 1; ring

abbrev pcOf (idx : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * idx)

def off13 (fromIdx toIdx : Nat) : BitVec 13 :=
  BitVec.ofNat 13 (if fromIdx ≤ toIdx then 4 * (toIdx - fromIdx) else 8192 - 4 * (fromIdx - toIdx))

def off21 (fromIdx toIdx : Nat) : BitVec 21 :=
  BitVec.ofNat 21 (if fromIdx ≤ toIdx then 4 * (toIdx - fromIdx) else 2097152 - 4 * (fromIdx - toIdx))

lemma pcOf_add4 (idx : Nat) (_h : idx < 300) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pcOf, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

lemma off13_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 300) (h2 : toIdx < 300) :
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

lemma off21_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 300) (h2 : toIdx < 300) :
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

lemma pcOf_add_off13 (fromIdx toIdx : Nat) (h1 : fromIdx < 300) (h2 : toIdx < 300) :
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

lemma pcOf_add_off21 (fromIdx toIdx : Nat) (h1 : fromIdx < 300) (h2 : toIdx < 300) :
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

/-- Parametric configuration of the 2 symmetric 2-state sign-flip loop states (`A` and `B`). -/
structure StateCfg where
  isRoleA  : Bool
  idxMain  : Nat
  idxNext  : Nat
  idxExitU : Nat
  idxExitV : Nat
  deriving DecidableEq

def StateCfg.uReg (c : StateCfg) : Reg := if c.isRoleA then .x8 else .x9
def StateCfg.vReg (c : StateCfg) : Reg := if c.isRoleA then .x9 else .x8
def StateCfg.nuReg (c : StateCfg) : Reg := if c.isRoleA then .x20 else .x21
def StateCfg.nvReg (c : StateCfg) : Reg := if c.isRoleA then .x21 else .x20
def StateCfg.dinReg (c : StateCfg) : Reg := if c.isRoleA then .x6 else .x7
def StateCfg.doutReg (c : StateCfg) : Reg := if c.isRoleA then .x7 else .x6

def StateCfg.idxGe5  (c : StateCfg) : Nat := c.idxMain + 10
def StateCfg.idxQ3a  (c : StateCfg) : Nat := c.idxMain + 12
def StateCfg.idxGe6  (c : StateCfg) : Nat := c.idxMain + 21
def StateCfg.idxGe7  (c : StateCfg) : Nat := c.idxMain + 32
def StateCfg.idxQ4s  (c : StateCfg) : Nat := c.idxMain + 43
def StateCfg.idxGe9  (c : StateCfg) : Nat := c.idxMain + 46
def StateCfg.idxQ5s  (c : StateCfg) : Nat := c.idxMain + 58
def StateCfg.idxQ6a  (c : StateCfg) : Nat := c.idxMain + 61
def StateCfg.idxDiv  (c : StateCfg) : Nat := c.idxMain + 70
def StateCfg.idxDivs (c : StateCfg) : Nat := c.idxMain + 83

def cfgA : StateCfg := ⟨true,  158, 47,  244, 252⟩
def cfgB : StateCfg := ⟨false, 47,  158, 252, 244⟩

def stateCfg (roleA : Bool) : StateCfg := if roleA then cfgA else cfgB

def hotPart (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 0,  .SLLI .x28 c.nuReg 2),
    (m + 1,  .SUB  c.doutReg c.dinReg .x28),
    (m + 2,  .BGE  c.doutReg c.nuReg (off13 (m + 2) c.idxGe5)),
    (m + 3,  .ADD  .x29 c.dinReg c.doutReg),
    (m + 4,  .SUB  c.nvReg c.nvReg .x29),
    (m + 5,  .BGEU c.nvReg c.nuReg (off13 (m + 5) c.idxExitU)),
    (m + 6,  .SLLI .x29 c.uReg 1),
    (m + 7,  .SUB  c.vReg c.vReg .x29),
    (m + 8,  .BLT  .x0 c.doutReg (off13 (m + 8) c.idxNext)),
    (m + 9,  .JAL  .x0 (off21 (m + 9) c.idxExitV)),
    (m + 10, .SUB  .x29 c.doutReg c.nuReg),
    (m + 11, .BGE  .x29 c.nuReg (off13 (m + 11) c.idxGe6)),
    (m + 12, .ADD  .x28 c.doutReg .x29),
    (m + 13, .SUB  c.doutReg c.nuReg .x29),
    (m + 14, .ADD  .x28 .x28 c.dinReg),
    (m + 15, .SUB  c.nvReg c.nvReg .x28),
    (m + 16, .SLLI .x29 c.uReg 1),
    (m + 17, .ADD  .x29 .x29 c.uReg),
    (m + 18, .SUB  c.vReg .x29 c.vReg),
    (m + 19, .BLTU c.nvReg c.nuReg (off13 (m + 19) c.idxNext)),
    (m + 20, .JAL  .x0 (off21 (m + 20) c.idxExitU)) ]

def ge6Part (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 21, .SUB  .x30 .x29 c.nuReg),
    (m + 22, .BGE  .x30 c.nuReg (off13 (m + 22) c.idxGe7)),
    (m + 23, .ADD  .x28 c.doutReg .x29),
    (m + 24, .ADD  .x28 .x28 c.dinReg),
    (m + 25, .SUB  c.nvReg c.nvReg .x28),
    (m + 26, .SLLI .x29 c.uReg 1),
    (m + 27, .ADD  .x29 .x29 c.uReg),
    (m + 28, .SUB  c.vReg c.vReg .x29),
    (m + 29, .ADDI c.doutReg .x30 0#12),
    (m + 30, .BLTU c.nvReg c.nuReg (off13 (m + 30) c.idxNext)),
    (m + 31, .JAL  .x0 (off21 (m + 31) c.idxExitU)) ]

def ge7Part (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 32, .SLLI .x31 .x28 1),
    (m + 33, .BGE  c.doutReg .x31 (off13 (m + 33) c.idxDiv)),
    (m + 34, .BGE  .x29 .x28 (off13 (m + 34) c.idxGe9)),
    (m + 35, .SLLI .x31 c.doutReg 2),
    (m + 36, .SUB  c.nvReg c.nvReg .x31),
    (m + 37, .BGEU c.nvReg c.nuReg (off13 (m + 37) c.idxExitU)),
    (m + 38, .SLLI .x30 c.uReg 2),
    (m + 39, .BGE  c.doutReg .x28 (off13 (m + 39) c.idxQ4s)),
    (m + 40, .SUB  c.doutReg .x28 c.doutReg),
    (m + 41, .SUB  c.vReg .x30 c.vReg),
    (m + 42, .JAL  .x0 (off21 (m + 42) c.idxNext)),
    (m + 43, .SUB  c.doutReg c.doutReg .x28),
    (m + 44, .SUB  c.vReg c.vReg .x30),
    (m + 45, .JAL  .x0 (off21 (m + 45) c.idxNext)) ]

def ge9Part (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 46, .SUB  .x31 .x30 .x28),
    (m + 47, .BGE  .x31 c.nuReg (off13 (m + 47) c.idxQ6a)),
    (m + 48, .SLLI .x30 .x29 2),
    (m + 49, .ADD  .x30 .x30 .x29),
    (m + 50, .SUB  c.nvReg c.nvReg .x30),
    (m + 51, .BGEU c.nvReg c.nuReg (off13 (m + 51) c.idxExitU)),
    (m + 52, .SLLI .x30 c.uReg 2),
    (m + 53, .ADD  .x30 .x30 c.uReg),
    (m + 54, .BGE  .x31 .x0 (off13 (m + 54) c.idxQ5s)),
    (m + 55, .SUB  c.doutReg .x0 .x31),
    (m + 56, .SUB  c.vReg .x30 c.vReg),
    (m + 57, .JAL  .x0 (off21 (m + 57) c.idxNext)),
    (m + 58, .ADDI c.doutReg .x31 0#12),
    (m + 59, .SUB  c.vReg c.vReg .x30),
    (m + 60, .JAL  .x0 (off21 (m + 60) c.idxNext)) ]

def q6aPart (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 61, .ADDI .x29 .x0 6#12),
    (m + 62, .MUL  .x28 .x30 .x29),
    (m + 63, .SUB  c.nvReg c.nvReg .x28),
    (m + 64, .BGEU c.nvReg c.nuReg (off13 (m + 64) c.idxExitU)),
    (m + 65, .MUL  .x28 c.uReg .x29),
    (m + 66, .SUB  c.vReg .x28 c.vReg),
    (m + 67, .SLLI .x29 c.nuReg 1),
    (m + 68, .SUB  c.doutReg .x29 .x31),
    (m + 69, .JAL  .x0 (off21 (m + 69) c.idxNext)) ]

def divPart (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  [ (m + 70, .ADD  .x28 c.dinReg c.nuReg),
    (m + 71, .SRLI .x28 .x28 1),
    (m + 72, .DIVU .x28 .x28 c.nuReg),
    (m + 73, .MUL  .x29 .x28 c.nuReg),
    (m + 74, .SUB  .x31 c.dinReg .x29),
    (m + 75, .MUL  .x30 .x28 .x31),
    (m + 76, .SUB  c.nvReg c.nvReg .x30),
    (m + 77, .BGEU c.nvReg c.nuReg (off13 (m + 77) c.idxExitU)),
    (m + 78, .MUL  .x30 .x28 c.uReg),
    (m + 79, .BGE  .x31 .x29 (off13 (m + 79) c.idxDivs)),
    (m + 80, .SUB  c.vReg .x30 c.vReg),
    (m + 81, .SUB  c.doutReg .x29 .x31),
    (m + 82, .JAL  .x0 (off21 (m + 82) c.idxNext)),
    (m + 83, .SUB  c.vReg c.vReg .x30),
    (m + 84, .SUB  c.doutReg .x31 .x29),
    (m + 85, .JAL  .x0 (off21 (m + 85) c.idxNext)) ]

/-- Fast chunked code lookup matching `image.code[idx]?`. -/
def getCode (idx : Nat) : Option (BitVec 32) :=
  if idx < 60 then code0[idx]?
  else if idx < 120 then code1[idx - 60]?
  else if idx < 180 then code2[idx - 120]?
  else if idx < 240 then code3[idx - 180]?
  else code4[idx - 240]?

lemma getCode_eq_image (idx : Nat) (h : idx < 262) : getCode idx = image.code[idx]? := by
  unfold getCode
  split_ifs with h0 h1 h2 h3
  · rw [get_code0 idx h0]
  · rw [show idx = 60 + (idx - 60) by omega, get_code1 (idx - 60) (by omega)]; simp
  · rw [show idx = 120 + (idx - 120) by omega, get_code2 (idx - 120) (by omega)]; simp
  · rw [show idx = 180 + (idx - 180) by omega, get_code3 (idx - 180) (by omega)]; simp
  · rw [show idx = 240 + (idx - 240) by omega, get_code4 (idx - 240) (by omega)]; simp

lemma image_code_get (idx : Nat) : image.code[idx]? = getCode idx := by
  by_cases h : idx < 262
  · exact (getCode_eq_image idx h).symm
  · have h1 : image.code[idx]? = none := List.getElem?_eq_none (by rw [image_code_length]; omega)
    have h2 : getCode idx = none := by
      unfold getCode
      split_ifs with h0 h1' h2' h3'
      · omega
      · omega
      · omega
      · omega
      · exact List.getElem?_eq_none (by rw [len_code4]; omega)
    rw [h1, h2]

def instrMatches (idx : Nat) (ins : Instr) : Bool :=
  match getCode idx >>= decodeInstruction with
  | some (.base i) => decide (i = ins)
  | _ => false

lemma fetch_of_instrMatches {s : State} {idx : Nat} {ins : Instr}
    (hm : instrMatches idx ins = true) (hpc : s.pc = pcOf idx) (hlt : idx < 300) :
    fetch image s = some (.base ins) := by
  unfold instrMatches at hm
  cases h : getCode idx >>= decodeInstruction with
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
      cases hcode : getCode idx with
      | none => simp [hcode] at h
      | some w => simp [hcode] at h ⊢; exact h
    | word _ _ _ _ => simp at hm
    | sraiw _ _ _ => simp at hm

def checkList (l : List (Nat × Instr)) : Bool :=
  l.all (fun p => instrMatches p.1 p.2)

lemma instr_of_mem {l : List (Nat × Instr)} (hcheck : checkList l = true)
    (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ l) : instrMatches idx ins = true :=
  List.all_eq_true.mp hcheck (idx, ins) hm

theorem check_hot (roleA : Bool) : checkList (hotPart (stateCfg roleA)) = true := by
  cases roleA <;> decide
theorem check_ge6 (roleA : Bool) : checkList (ge6Part (stateCfg roleA)) = true := by
  cases roleA <;> decide
theorem check_ge7 (roleA : Bool) : checkList (ge7Part (stateCfg roleA)) = true := by
  cases roleA <;> decide
theorem check_ge9 (roleA : Bool) : checkList (ge9Part (stateCfg roleA)) = true := by
  cases roleA <;> decide
theorem check_q6a (roleA : Bool) : checkList (q6aPart (stateCfg roleA)) = true := by
  cases roleA <;> decide
theorem check_div (roleA : Bool) : checkList (divPart (stateCfg roleA)) = true := by
  cases roleA <;> decide

/-- Loop invariant at `stateCfg roleA` (`pcOf c.idxMain`), with `2 * u.dot v ≥ 0` ALWAYS! -/
structure LoopInv (roleA : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop where
  pc   : s.pc = pcOf (stateCfg roleA).idxMain
  a1   : s.getReg .x11 = BitVec.ofNat 64 outBase
  up   : s.getReg (stateCfg roleA).uReg = BitVec.ofInt 64 (pack u)
  vp   : s.getReg (stateCfg roleA).vReg = BitVec.ofInt 64 (pack v)
  nu   : s.getReg (stateCfg roleA).nuReg = BitVec.ofInt 64 u.norm
  nv   : s.getReg (stateCfg roleA).nvReg = BitVec.ofInt 64 v.norm
  d2   : s.getReg (stateCfg roleA).dinReg = BitVec.ofInt 64 (2 * u.dot v)

/-- Exit invariant at `exit_A` (`idx = 244`) or `exit_B` (`idx = 252`). -/
structure ExitInv (isRoleA : Bool) (w : Vec2) (outBase : Nat) (s : State) : Prop where
  pc : s.pc = pcOf (if isRoleA then 244 else 252)
  a1 : s.getReg .x11 = BitVec.ofNat 64 outBase
  wp : s.getReg (if isRoleA then .x8 else .x9) = BitVec.ofInt 64 (pack w)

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
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getReg rs1 - s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.SUB rd rs1 rs2),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) rfl rfl, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · simp [execInstrBr, getReg_setReg_eq _ _ _ hnz]
  · intro r hr; simp [execInstrBr, getReg_setReg_ne _ _ _ _ hr]

lemma run_mul (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : instrMatches idx (.MUL rd rs1 rs2) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 300) (hnz : rd ≠ .x0) :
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
    (h1 : idx < 300) (h2 : tgt < 300) :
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
    (h1 : idx < 300) (h2 : tgt < 300) :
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
    (h1 : idx < 300) (h2 : tgt < 300) :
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
    (h1 : idx < 300) (h2 : tgt < 300) :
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
    (h1 : idx < 300) (h2 : tgt < 300) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = pcOf tgt ∧ ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.JAL .x0 (off21 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · simp [execInstrBr, MachineState.setReg, MachineState.setPC, hpc, pcOf_add_off21 idx tgt h1 h2]
  · intro r; simp [execInstrBr, MachineState.setReg]

end Primitives

/-- Outcome of a single main-loop step in 2-state sign-flip SWAR (starting at `pcOf c.idxMain`, `pcOf c.idxQ3a`, or `pcOf c.idxGe6`). -/
inductive StepResult (regs : MemoryRegions) (roleA : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop where
  | exitU (c : Nat) (s' : State)
      (hrun : GuardedRunsLE regs image s s' c c)
      (hex : ExitInv roleA u outBase s')
      (hred : ∃ v', u.det v' = u.det v ∧ u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm)
      (hbud : LoopBudget c u v)
  | exitV (c : Nat) (v' : Vec2) (s' : State)
      (hrun : GuardedRunsLE regs image s s' c c)
      (hex : ExitInv (!roleA) v' outBase s')
      (hv' : v' = v.subMul 2 u)
      (hlt : v'.norm < u.norm)
      (hred : |2 * v'.dot u| ≤ v'.norm)
      (hbud : LoopBudget c u v)
  | cont (q ssame : Int) (c : Nat) (vnext : Vec2) (s' : State)
      (hrun : GuardedRunsLE regs image s s' c c)
      (hinv : LoopInv (!roleA) vnext u outBase s')
      (hvnext : (ssame = 1 ∧ vnext = v.subMul q u) ∨ (ssame = -1 ∧ vnext = vecNeg (v.subMul q u)))
      (hv'_lt : (v.subMul q u).norm < u.norm)
      (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
      (hd2'_nn : 0 ≤ 2 * vnext.dot u)
      (hd2'_sign : 2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)|)
      (hq2_dpos : q = 2 → 1 ≤ |2 * u.dot (v.subMul q u)|)
      (hbucket : (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
                 (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
                 (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|))
      (hcond : MainCond q ssame c)

end HermiteSVP.Mid2S
