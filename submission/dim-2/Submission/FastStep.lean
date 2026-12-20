import Submission.FastCode
import Submission.FastInput
import Submission.Potential

namespace HermiteSVP.Fast244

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

lemma pcOf_add4 (idx : Nat) (_h : idx < 500) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pcOf, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

lemma off13_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 500) (h2 : toIdx < 500) :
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

lemma off21_eq_ofInt (fromIdx toIdx : Nat) (h1 : fromIdx < 500) (h2 : toIdx < 500) :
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

lemma pcOf_add_off13 (fromIdx toIdx : Nat) (h1 : fromIdx < 500) (h2 : toIdx < 500) :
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

lemma pcOf_add_off21 (fromIdx toIdx : Nat) (h1 : fromIdx < 500) (h2 : toIdx < 500) :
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

/-- Parametric configuration of the 4 loop states `(A_pos, A_neg, B_pos, B_neg)`. -/
structure StateCfg where
  isRoleA     : Bool
  isPos       : Bool
  idxMain     : Nat
  idxG3       : Nat
  idxExitU    : Nat
  idxExitV    : Nat
  idxSame     : Nat
  idxAlt      : Nat
  fallToSame  : Bool
  fallToExitV : Bool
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
def StateCfg.idxG4 (c : StateCfg) : Nat := c.idxG3 + 14
def StateCfg.idxG5 (c : StateCfg) : Nat := c.idxG3 + 26
def StateCfg.idxDiv (c : StateCfg) : Nat := c.idxG3 + 40

def cfgApos : StateCfg := ⟨true,  true,  68,  134, 90,  121, 79,  109, true,  false⟩
def cfgAneg : StateCfg := ⟨true,  false, 98,  188, 90,  121, 109, 79,  true,  false⟩
def cfgBpos : StateCfg := ⟨false, true,  79,  242, 121, 90,  68,  98,  false, true⟩
def cfgBneg : StateCfg := ⟨false, false, 109, 296, 121, 90,  98,  68,  false, false⟩

def stateCfg (roleA isPos : Bool) : StateCfg :=
  match roleA, isPos with
  | true,  true  => cfgApos
  | true,  false => cfgAneg
  | false, true  => cfgBpos
  | false, false => cfgBneg

/-- Exact expected instruction list for a `StateCfg` (Main block + G3..Div block). -/
def mainInstrs (c : StateCfg) : List (Nat × Instr) :=
  let m := c.idxMain
  let base : List (Nat × Instr) := [
    (m + 0,  .SLLI .x28 c.nuReg 2),
    (m + 1,  .SUB  c.doutReg c.dinReg .x28),
    (m + 2,  .BGE  c.doutReg c.nuReg (off13 (m + 2) c.idxG3)),
    (m + 3,  .ADD  .x29 c.doutReg c.nuReg),
    (m + 4,  .BGE  .x0 .x29 (off13 (m + 4) c.idxExitU)),
    (m + 5,  .ADD  .x29 c.dinReg c.doutReg),
    (m + 6,  .SUB  c.nvReg c.nvReg .x29),
    (m + 7,  .BGEU c.nvReg c.nuReg (off13 (m + 7) c.idxExitU)),
    (m + 8,  .SLLI .x29 c.uReg 1),
    (m + 9,  c.vop c.vReg c.vReg .x29)
  ]
  if c.fallToSame then
    base ++ [(m + 10, .BGE .x0 c.doutReg (off13 (m + 10) c.idxExitV))]
  else if c.fallToExitV then
    base ++ [(m + 10, .BLT .x0 c.doutReg (off13 (m + 10) c.idxSame))]
  else
    base ++ [
      (m + 10, .BLT .x0 c.doutReg (off13 (m + 10) c.idxSame)),
      (m + 11, .JAL .x0 (off21 (m + 11) c.idxExitV))
    ]

def g3Part (c : StateCfg) : List (Nat × Instr) :=
  let g3 := c.idxG3
  let g4 := c.idxG4
  [ (g3 + 0,  .SUB  .x29 .x28 c.nuReg),
    (g3 + 1,  .BGE  c.doutReg .x29 (off13 (g3 + 1) g4)),
    (g3 + 2,  .ADD  .x28 c.doutReg c.nuReg),
    (g3 + 3,  .SUB  c.doutReg .x29 .x28),
    (g3 + 4,  .SLLI .x29 .x28 1),
    (g3 + 5,  .ADD  .x29 .x29 .x28),
    (g3 + 6,  .SUB  c.nvReg c.nvReg .x29),
    (g3 + 7,  .BGEU c.nvReg c.nuReg (off13 (g3 + 7) c.idxExitU)),
    (g3 + 8,  .SLLI .x29 c.uReg 1),
    (g3 + 9,  .ADD  .x29 .x29 c.uReg),
    (g3 + 10, c.vop c.vReg c.vReg .x29),
    (g3 + 11, .BLT  .x0 c.doutReg (off13 (g3 + 11) c.idxAlt)),
    (g3 + 12, .SUB  c.doutReg .x0 c.doutReg),
    (g3 + 13, .JAL  .x0 (off21 (g3 + 13) c.idxSame)) ]

def g4Part (c : StateCfg) : List (Nat × Instr) :=
  let g4 := c.idxG4
  let g5 := c.idxG5
  [ (g4 + 0,  .SUB  c.doutReg c.doutReg .x28),
    (g4 + 1,  .BGE  c.doutReg c.nuReg (off13 (g4 + 1) g5)),
    (g4 + 2,  .ADD  .x28 c.dinReg c.doutReg),
    (g4 + 3,  .SLLI .x28 .x28 1),
    (g4 + 4,  .SUB  c.nvReg c.nvReg .x28),
    (g4 + 5,  .BGEU c.nvReg c.nuReg (off13 (g4 + 5) c.idxExitU)),
    (g4 + 6,  .SLLI .x28 c.uReg 2),
    (g4 + 7,  c.vop c.vReg c.vReg .x28),
    (g4 + 8,  .SUB  c.doutReg .x0 c.doutReg),
    (g4 + 9,  .BLT  .x0 c.doutReg (off13 (g4 + 9) c.idxAlt)),
    (g4 + 10, .SUB  c.doutReg .x0 c.doutReg),
    (g4 + 11, .JAL  .x0 (off21 (g4 + 11) c.idxSame)) ]

def g5Part (c : StateCfg) : List (Nat × Instr) :=
  let g5 := c.idxG5
  let dv := c.idxDiv
  [ (g5 + 0,  .BGE  c.doutReg .x29 (off13 (g5 + 0) dv)),
    (g5 + 1,  .ADD  .x28 c.doutReg .x29),
    (g5 + 2,  .SLLI .x29 c.nuReg 1),
    (g5 + 3,  .SUB  c.doutReg .x29 c.doutReg),
    (g5 + 4,  .SLLI .x29 .x28 2),
    (g5 + 5,  .ADD  .x29 .x29 .x28),
    (g5 + 6,  .SUB  c.nvReg c.nvReg .x29),
    (g5 + 7,  .BGEU c.nvReg c.nuReg (off13 (g5 + 7) c.idxExitU)),
    (g5 + 8,  .SLLI .x29 c.uReg 2),
    (g5 + 9,  .ADD  .x29 .x29 c.uReg),
    (g5 + 10, c.vop c.vReg c.vReg .x29),
    (g5 + 11, .BLT  .x0 c.doutReg (off13 (g5 + 11) c.idxAlt)),
    (g5 + 12, .SUB  c.doutReg .x0 c.doutReg),
    (g5 + 13, .JAL  .x0 (off21 (g5 + 13) c.idxSame)) ]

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
    (hm : instrMatches idx ins = true) (hpc : s.pc = pcOf idx) (hlt : idx < 500) :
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

theorem check_main (roleA isPos : Bool) : checkList (mainInstrs (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide

theorem check_g3 (roleA isPos : Bool) : checkList (g3Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide

theorem check_g4 (roleA isPos : Bool) : checkList (g4Part (stateCfg roleA isPos)) = true := by
  cases roleA <;> cases isPos <;> decide

theorem check_g5 (roleA isPos : Bool) : checkList (g5Part (stateCfg roleA isPos)) = true := by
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

/-- Exit invariant at `exit_A` (`idx = 90`) or `exit_B` (`idx = 121`). -/
structure ExitInv (isRoleA : Bool) (w : Vec2) (outBase : Nat) (s : State) : Prop where
  pc : s.pc = pcOf (if isRoleA then 90 else 121)
  a1 : s.getReg .x11 = BitVec.ofNat 64 outBase
  wp : s.getReg (if isRoleA then .x8 else .x9) = BitVec.ofInt 64 (pack w)

/-- Helper: executing `vop` updates `vReg` from `pack v` to `pack (v.subMul (sgn * q) u)`! -/
private lemma vop_pack (c : StateCfg) (u v : Vec2) (q : Int) :
    (if c.isPos then
      BitVec.ofInt 64 (pack v) - BitVec.ofInt 64 (q * pack u)
     else
      BitVec.ofInt 64 (pack v) + BitVec.ofInt 64 (q * pack u)) =
    BitVec.ofInt 64 (pack (v.subMul (c.sgn * q) u)) := by
  cases h : c.isPos
  · simp [StateCfg.sgn, h, ← ofInt_mul, pack_addMul]
  · simp [StateCfg.sgn, h, ← ofInt_mul, pack_subMul]

/-! ### Single-instruction opaque execution primitives (zero chained `let` blowup!) -/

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

private lemma setPC_getReg (s : State) (pc' : Word) (r : Reg) :
    (s.setPC pc').getReg r = s.getReg r := by
  simp [MachineState.getReg, MachineState.setPC]

lemma run_slli (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hm : instrMatches idx (.SLLI rd rs1 sh) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (hlt : idx < 500) (hnz : rd ≠ .x0) :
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
    (h1 : idx < 500) (h2 : tgt < 500) :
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
    (h1 : idx < 500) (h2 : tgt < 500) :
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
    (h1 : idx < 500) (h2 : tgt < 500) :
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
    (h1 : idx < 500) (h2 : tgt < 500) :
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
    (h1 : idx < 500) (h2 : tgt < 500) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf tgt ∧
      ∀ r, s'.getReg r = s.getReg r := by
  refine ⟨execInstrBr s (.JAL .x0 (off21 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_⟩
  · simp only [execInstrBr, MachineState.setPC, hpc, pcOf_add_off21 idx tgt h1 h2]
  · intro r; cases r <;> simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]

end Primitives

/-- Outcome of executing `G3..Div` (starting from `pcOf c.idxG3` with `x28 = 4*nu`, `dout = d2 - 4*nu ≥ nu`,
where `d2 = c.sgn * (2 * u.dot v) ≥ 5 * u.norm`).
Notice `step_g3_all` does NOT assume `|2 * u.dot v| ≤ v.norm`, so it is shared by BOTH `loop` and `R0`! -/
def G3Result (regs : MemoryRegions) (roleA isPos : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop :=
  let c := stateCfg roleA isPos
  (∃ q tc s',
    GuardedRunsLE regs image s s' tc tc ∧
    ExitInv roleA u outBase s' ∧
    u.norm ≤ (v.subMul (c.sgn * q) u).norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    ((q = 3 ∧ tc = 8 ∧ 5 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 4 ∧ tc = 8 ∧ 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 5 ∧ tc = 12 ∧ 9 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (6 ≤ q ∧ tc = 18 ∧ (2 * q - 1) * u.norm ≤ c.sgn * (2 * u.dot v))))
  ∨
  (∃ (q : Int) (nextPos : Bool) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧
    LoopInv (!roleA) nextPos (v.subMul (c.sgn * q) u) u outBase s' ∧
    (v.subMul (c.sgn * q) u).norm < u.norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    (if nextPos == isPos then 0 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))
     else c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) < 0) ∧
    ((q = 3 ∧ nextPos = !isPos ∧ tc = 12 ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∨
     (q = 3 ∧ nextPos = isPos  ∧ tc = 14 ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∨
     (q = 4 ∧ nextPos = !isPos ∧ tc = 12) ∨
     (q = 4 ∧ nextPos = isPos  ∧ tc = 14) ∨
     (q = 5 ∧ nextPos = !isPos ∧ tc = 16) ∨
     (q = 5 ∧ nextPos = isPos  ∧ tc = 18) ∨
     (6 ≤ q ∧ nextPos = !isPos ∧ tc = 23) ∨
     (6 ≤ q ∧ nextPos = isPos  ∧ tc = 25)))

/-- Helper: finalize a `blt x0, dout, idxAlt; sub dout, x0, dout; jal idxSame` tail (1 cyc alt / 3 cyc same).
Here `dout` holds `-d2' = c.sgn * (-(2 * u.dot v'))`, so `0 < dout` means alt-sign (`nextPos = !isPos`)
and `dout ≤ 0` means same-sign (`nextPos = isPos`)! -/
private lemma finish_sign_tail {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2}
    {q : Int} {outBase idx : Nat} {s : State}
    (h1 : idx < 490)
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
  have hlt_alt : c.idxAlt < 500 := by cases roleA <;> cases isPos <;> decide
  have hlt_same : c.idxSame < 500 := by cases roleA <;> cases isPos <;> decide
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
      have hsign_alt : (stateCfg (!roleA) (!isPos)).sgn = -c.sgn := by
        cases roleA <;> cases isPos <;> decide
      have hreg_eq : (stateCfg (!roleA) (!isPos)).dinReg = c.doutReg := by
        cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_alt, hcomm, hdout]; congr 1; ring
  · intro hnpos
    have hbr : ¬ (s.getReg .x0).slt (s.getReg c.doutReg) = true := by rw [hslt_iff]; exact hnpos
    simp only [hbr, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hd2, reg2⟩ := run_sub regs hm1 pc1 (by omega) hdnz
    obtain ⟨s3, r3, pc3, reg3⟩ := run_jal0 regs hm2 pc2 (by omega) hlt_same
    have hne_a1 : .x11 ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hne_u : c.uReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hne_v : c.vReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hne_nu : c.nuReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    have hne_nv : c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
    refine ⟨s3, (r1.thenDo r2).thenDo r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc3]; congr 1; cases roleA <;> cases isPos <;> rfl
    · rw [reg3, reg2 _ hne_a1, reg1]; exact ha1
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hu)
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnv')
    · rw [reg3]; cases roleA <;> cases isPos <;> (rw [reg2 _ (by decide), reg1]; exact hnu)
    · rw [reg3]
      have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by
        cases roleA <;> cases isPos <;> rfl
      have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by
        cases roleA <;> cases isPos <;> rfl
      rw [hreg_eq, hsign_same, hcomm, hd2, show s1.getReg .x0 = 0#64 from rfl, reg1, hdout, ofInt_neg]
      congr 1; ring

/-! ### Parametric block execution: `step_div`, `step_g5`, `step_g4`, `step_g3_all`, `step_loop_one` -/

private lemma instr_of_mem {l : List (Nat × Instr)} (hcheck : checkList l = true)
    (idx : Nat) (ins : Instr) (hm : (idx, ins) ∈ l) : instrMatches idx ins = true :=
  instrMatches_of_mem hcheck hm

/-- General `divu` fallback (`q ≥ 6`) starting at `pcOf c.idxDiv` with 5 cycles already spent from `g3`. -/
private theorem step_div {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 5 5)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxDiv)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 11 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set dv := c.idxDiv
  have hdv : dv < 450 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 500 := by cases roleA <;> cases isPos <;> decide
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
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ .x30 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by
    cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ .x30 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by
    cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ .x30 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by
    cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ .x30 ∧ c.nvReg ≠ c.doutReg := by
    cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ .x30 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by
    cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ .x30 ∧ c.doutReg ≠ c.nvReg := by
    cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ Reg.x30 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by
    cases roleA <;> cases isPos <;> decide
  set q := roundPos d2 u.norm
  set v' := v.subMul (c.sgn * q) u
  have heven : 2 ∣ d2 := ⟨c.sgn * u.dot v, by dsimp only [d2]; ring⟩
  have hq6 : 6 ≤ q := roundPos_ge (by linarith) heven (by omega)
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
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (d2 + u.norm) := by
    rw [hx28_1, hd2, hnu, ofInt_add]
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
  have r08 : GuardedRunsLE regs image s0 s8 18 18 :=
    (rpre.thenDo (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken
      (by omega) (by omega)
  have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
    rw [hvnv_7, hs7_nu]
    exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
    refine ⟨q, 18, s8, r08, ?_, hdone, hd2'_abs, Or.inr (Or.inr (Or.inr ⟨hq6, rfl, ?_⟩))⟩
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
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.2.1,
        reg9 _ hd_a1.2.2.2.1, reg8, hs7_a1]
    have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.2.1,
        reg9 _ hd_u.2.2.2.1, reg8, hs7_u]
    have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.2.1,
        reg9 _ hd_nu.2.2.2.1, reg8, hs7_nu]
    have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.2.1,
        reg9 _ hd_nv.2.2.2, reg8, hvnv_7]
    have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.2.2.1, hvdout_9]
    have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
      have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg10 _ hd_v.2.2.1, reg9 _ hd_v.2.2.2.1, reg8, hs7_v]
      have hx30 : s10.getReg .x30 = BitVec.ofInt 64 (q * pack u) := by
        rw [hx30_10, reg9 _ hd_dout.1.symm, reg8, reg7 _ hd_nv.1.symm, reg6 _ (by decide),
          reg5 _ hd_dout.1.symm, reg4 _ (by decide), hv28_3, reg9 _ hd_u.2.2.2.1, reg8, hs7_u, ofInt_mul]
      rw [hv_11, hv10, hx30]; exact vop_pack c u v q
    have r011 : GuardedRunsLE regs image s0 s11 22 22 :=
      (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
    have h62 : (2^35 : Int) < 2^62 := by norm_num
    obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := q) (by omega)
      (instr_of_mem hc (dv + 11) (.BLT .x0 c.doutReg (off13 (dv + 11) c.idxAlt)) (by simp [divPart, c, dv]))
      (instr_of_mem hc (dv + 12) (.SUB c.doutReg .x0 c.doutReg) (by simp [divPart, c, dv]))
      (instr_of_mem hc (dv + 13) (.JAL .x0 (off21 (dv + 13) c.idxSame)) (by simp [divPart, c, dv]))
      pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout (by linarith)
    by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
    · obtain ⟨s12, r12, hinv⟩ := halt hneg
      refine ⟨q, !isPos, 23, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq6, rfl, rfl⟩))))))⟩
      cases isPos <;> simp <;> linarith
    · obtain ⟨s12, r12, hinv⟩ := hsame hneg
      refine ⟨q, isPos, 25, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq6, rfl, rfl⟩))))))⟩
      cases isPos <;> simp <;> linarith

/-- `g5` block (`q = 5` or branch to `div` for `q ≥ 6`), entered at `pcOf c.idxG5` with 4 cycles spent from `g3`. -/
private theorem step_g5 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 4 4)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxG5)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (3 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 8 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 9 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g5 := c.idxG5
  have hg5 : g5 < 450 := by cases roleA <;> cases isPos <;> decide
  have hdv : c.idxDiv < 500 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 500 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_g5 roleA isPos
  obtain ⟨s1, r1, pc1, reg1⟩ := run_bge regs (instr_of_mem hc g5 (.BGE c.doutReg .x29 (off13 g5 c.idxDiv)) (by simp [g5Part, c, g5])) hpc (by omega) hdv
  have hslt_iff : (s.getReg c.doutReg).slt (s.getReg .x29) = true ↔ d2 < 11 * u.norm := by
    rw [hdout, hx29]
    have h63 : (2^36 : Int) + 8 * 2^35 < 2^63 := by norm_num
    rw [ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
    omega
  by_cases hge11 : 11 * u.norm ≤ d2
  · have hnot : ¬ (s.getReg c.doutReg).slt (s.getReg .x29) = true := by rw [hslt_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc1
    exact step_div ((rpre.thenDo r1).weaken (by omega) (by omega)) pc1
      (by rw [reg1]; exact ha1) (by rw [reg1]; exact hu) (by rw [reg1]; exact hv)
      (by rw [reg1]; exact hnu) (by rw [reg1]; exact hnv) (by rw [reg1]; exact hd2)
      hnu1 hnu_lt hnv_lt hge11 hd2_lt
  · have hlt11 : d2 < 11 * u.norm := by omega
    have hslt : (s.getReg c.doutReg).slt (s.getReg .x29) = true := hslt_iff.mpr hlt11
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc1
    obtain ⟨s2, r2, pc2, hx28_2, reg2⟩ := run_add regs (instr_of_mem hc (g5 + 1) (.ADD .x28 c.doutReg .x29) (by simp [g5Part, c, g5])) pc1 (by omega) (by decide)
    obtain ⟨s3, r3, pc3, hx29_3, reg3⟩ := run_slli regs (instr_of_mem hc (g5 + 2) (.SLLI .x29 c.nuReg 1) (by simp [g5Part, c, g5])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hdout_4, reg4⟩ := run_sub regs (instr_of_mem hc (g5 + 3) (.SUB c.doutReg .x29 c.doutReg) (by simp [g5Part, c, g5])) pc3 (by omega) hdnz
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (g5 + 4) (.SLLI .x29 .x28 2) (by simp [g5Part, c, g5])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (g5 + 5) (.ADD .x29 .x29 .x28) (by simp [g5Part, c, g5])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g5 + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [g5Part, c, g5])) pc6 (by omega) hnvnz
    obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g5 + 7) (.BGEU c.nvReg c.nuReg (off13 (g5 + 7) c.idxExitU)) (by simp [g5Part, c, g5])) pc7 (by omega) hexu
    have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by
      cases roleA <;> cases isPos <;> decide
    have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by
      cases roleA <;> cases isPos <;> decide
    have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by
      cases roleA <;> cases isPos <;> decide
    have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by
      cases roleA <;> cases isPos <;> decide
    have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by
      cases roleA <;> cases isPos <;> decide
    have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by
      cases roleA <;> cases isPos <;> decide
    set v' := v.subMul (c.sgn * 5) u
    have hsq : c.sgn ^ 2 = 1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 10 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; nlinarith
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 5 * (d2 - 5 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; nlinarith
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv28_2 : s2.getReg .x28 = BitVec.ofInt 64 (d2 - 5 * u.norm) := by
      rw [hx28_2, reg1, reg1, hdout, hx29, ofInt_add]; congr 1; ring
    have hv29_3 : s3.getReg .x29 = BitVec.ofInt 64 (2 * u.norm) := by
      rw [hx29_3, reg2 _ hd_nu.1, reg1, hnu, ofInt_slli]; congr 1; norm_num; ring
    have hvdout_4 : s4.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [hdout_4, hv29_3, reg3 _ hd_dout.2.1, reg2 _ hd_dout.1, reg1, hdout, ofInt_sub, hd2'_eq]
      congr 1; ring
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (4 * (d2 - 5 * u.norm)) := by
      rw [hx29_5, reg4 _ hd_dout.1.symm, reg3 _ (by decide), hv28_2, ofInt_slli]; congr 1; norm_num; ring
    have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (5 * (d2 - 5 * u.norm)) := by
      rw [hx29_6, hv29_5, reg5 _ (by decide), reg4 _ hd_dout.1.symm, reg3 _ (by decide), hv28_2, ofInt_add]
      congr 1; ring
    have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_7, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.1, reg4 _ hd_nv.2.2, reg3 _ hd_nv.2.1,
        reg2 _ hd_nv.1, reg1, hnv, hv29_6, ofInt_sub, hnv'_eq]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.1, reg4 _ hd_nu.2.2.1,
        reg3 _ hd_nu.2.1, reg2 _ hd_nu.1, reg1, hnu]
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.1, reg4 _ hd_a1.2.2.1,
        reg3 _ hd_a1.2.1, reg2 _ hd_a1.1, reg1, ha1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.1, reg5 _ hd_u.2.1, reg4 _ hd_u.2.2.1,
        reg3 _ hd_u.2.1, reg2 _ hd_u.1, reg1, hu]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.1, reg5 _ hd_v.2.1, reg4 _ hd_v.2.2.1,
        reg3 _ hd_v.2.1, reg2 _ hd_v.1, reg1, hv]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg7 _ hd_dout.2.2, reg6 _ hd_dout.2.1, reg5 _ hd_dout.2.1, hvdout_4]
    have r08 : GuardedRunsLE regs image s0 s8 12 12 :=
      (rpre.thenDo (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8)).weaken
        (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_7, hs7_nu]
      exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
      refine ⟨5, 12, s8, r08, ?_, hdone, hd2'_abs, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩))⟩
      refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
      · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
      obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (instr_of_mem hc (g5 + 8) (.SLLI .x29 c.uReg 2) (by simp [g5Part, c, g5])) pc8 (by omega) (by decide)
      obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_add regs (instr_of_mem hc (g5 + 9) (.ADD .x29 .x29 c.uReg) (by simp [g5Part, c, g5])) pc9 (by omega) (by decide)
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g5 + 10) (c.vop c.vReg c.vReg .x29) (by simp [g5Part, c, g5])) pc10 (by omega) hvnz
      have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.1, reg9 _ hd_a1.2.1, reg8, hs7_a1]
      have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.1, reg9 _ hd_u.2.1, reg8, hs7_u]
      have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.1, reg9 _ hd_nu.2.1, reg8, hs7_nu]
      have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.1, reg9 _ hd_nv.2.1, reg8, hvnv_7]
      have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.2.1, reg9 _ hd_dout.2.1, reg8, hs7_dout]
      have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
          rw [reg10 _ hd_v.2.1, reg9 _ hd_v.2.1, reg8, hs7_v]
        have hx29_v : s10.getReg .x29 = BitVec.ofInt 64 (5 * pack u) := by
          rw [hx29_10, hx29_9, reg9 _ hd_u.2.1, reg8, hs7_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
        rw [hv_11, hv10, hx29_v]; exact vop_pack c u v 5
      have r011 : GuardedRunsLE regs image s0 s11 15 15 :=
        (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
      have h62 : (2^35 : Int) < 2^62 := by norm_num
      obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 5) (by omega)
        (instr_of_mem hc (g5 + 11) (.BLT .x0 c.doutReg (off13 (g5 + 11) c.idxAlt)) (by simp [g5Part, c, g5]))
        (instr_of_mem hc (g5 + 12) (.SUB c.doutReg .x0 c.doutReg) (by simp [g5Part, c, g5]))
        (instr_of_mem hc (g5 + 13) (.JAL .x0 (off21 (g5 + 13) c.idxSame)) (by simp [g5Part, c, g5]))
        pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout (by linarith)
      by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
      · obtain ⟨s12, r12, hinv⟩ := halt hneg
        refine ⟨5, !isPos, 16, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
        cases isPos <;> simp <;> linarith
      · obtain ⟨s12, r12, hinv⟩ := hsame hneg
        refine ⟨5, isPos, 18, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))⟩
        cases isPos <;> simp <;> linarith

/-- `g4` block (`q = 4` or branch to `g5` for `q ≥ 5`), entered at `pcOf c.idxG4` with 2 cycles spent from `g3`. -/
private theorem step_g4 {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat}
    {s0 s : State}
    (rpre : GuardedRunsLE regs image s0 s 2 2)
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxG4)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hx29 : s.getReg .x29 = BitVec.ofInt 64 (3 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 7 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s0 := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g4 := c.idxG4
  have hg4 : g4 < 450 := by cases roleA <;> cases isPos <;> decide
  have hg5 : c.idxG5 < 500 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 500 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_g4 roleA isPos
  obtain ⟨s1, r1, pc1, hdout_1, reg1⟩ := run_sub regs (instr_of_mem hc g4 (.SUB c.doutReg c.doutReg .x28) (by simp [g4Part, c, g4])) hpc (by omega) hdnz
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g4 + 1) (.BGE c.doutReg c.nuReg (off13 (g4 + 1) c.idxG5)) (by simp [g4Part, c, g4])) pc1 (by omega) hg5
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hvdout_1 : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 8 * u.norm) := by
    rw [hdout_1, hdout, hx28, ofInt_sub]; congr 1; ring
  have hs1_nu : s1.getReg c.nuReg = BitVec.ofInt 64 u.norm := by rw [reg1 _ hd_nu.2.1, hnu]
  have hslt_iff : (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true ↔ d2 < 9 * u.norm := by
    rw [hvdout_1, hs1_nu]
    have h63 : (2^36 : Int) + 8 * 2^35 < 2^63 := by norm_num
    rw [ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
    omega
  by_cases hge9 : 9 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true := by rw [hslt_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_g5 (((rpre.thenDo r1).thenDo r2).weaken (by omega) (by omega)) pc2
      (by rw [reg2, reg1 _ hd_a1.2.1]; exact ha1)
      (by rw [reg2, reg1 _ hd_u.2.1]; exact hu)
      (by rw [reg2, reg1 _ hd_v.2.1]; exact hv)
      (by rw [reg2]; exact hs1_nu)
      (by rw [reg2, reg1 _ hd_nv.2]; exact hnv)
      (by rw [reg2, reg1 _ hd_din.2.1]; exact hd2)
      (by rw [reg2, reg1 _ (by cases roleA <;> cases isPos <;> decide)]; exact hx29)
      (by rw [reg2]; exact hvdout_1)
      hnu1 hnu_lt hnv_lt hge9 hd2_lt
  · have hlt9 : d2 < 9 * u.norm := by omega
    have hslt : (s1.getReg c.doutReg).slt (s1.getReg c.nuReg) = true := hslt_iff.mpr hlt9
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (g4 + 2) (.ADD .x28 c.dinReg c.doutReg) (by simp [g4Part, c, g4])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hx28_4, reg4⟩ := run_slli regs (instr_of_mem hc (g4 + 3) (.SLLI .x28 .x28 1) (by simp [g4Part, c, g4])) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, hnv_5, reg5⟩ := run_sub regs (instr_of_mem hc (g4 + 4) (.SUB c.nvReg c.nvReg .x28) (by simp [g4Part, c, g4])) pc4 (by omega) hnvnz
    obtain ⟨s6, r6, pc6, reg6⟩ := run_bgeu regs (instr_of_mem hc (g4 + 5) (.BGEU c.nvReg c.nuReg (off13 (g4 + 5) c.idxExitU)) (by simp [g4Part, c, g4])) pc5 (by omega) hexu
    set v' := v.subMul (c.sgn * 4) u
    have hsq : c.sgn ^ 2 = 1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 8 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; nlinarith
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 4 * (d2 - 4 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; nlinarith
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (2 * (d2 - 4 * u.norm)) := by
      rw [hx28_3, reg2, reg2, reg1 _ hd_din.2.1, hd2, hvdout_1, ofInt_add]; congr 1; ring
    have hv28_4 : s4.getReg .x28 = BitVec.ofInt 64 (4 * (d2 - 4 * u.norm)) := by
      rw [hx28_4, hv28_3, ofInt_slli]; congr 1; norm_num; ring
    have hvnv_5 : s5.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_5, reg4 _ hd_nv.1, reg3 _ hd_nv.1, reg2, reg1 _ hd_nv.2, hnv, hv28_4, ofInt_sub, hnv'_eq]
    have hs5_nu : s5.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg5 _ hd_nu.2.2, reg4 _ hd_nu.1, reg3 _ hd_nu.1, reg2, hs1_nu]
    have hs5_a1 : s5.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg5 _ hd_a1.2.2, reg4 _ hd_a1.1, reg3 _ hd_a1.1, reg2, reg1 _ hd_a1.2.1, ha1]
    have hs5_u : s5.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg5 _ hd_u.2.2, reg4 _ hd_u.1, reg3 _ hd_u.1, reg2, reg1 _ hd_u.2.1, hu]
    have hs5_v : s5.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg5 _ hd_v.2.2, reg4 _ hd_v.1, reg3 _ hd_v.1, reg2, reg1 _ hd_v.2.1, hv]
    have hs5_dout : s5.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
      rw [reg5 _ hd_dout.2, reg4 _ hd_dout.1, reg3 _ hd_dout.1, reg2, hvdout_1, hd2'_eq]
    have r06 : GuardedRunsLE regs image s0 s6 8 8 :=
      (rpre.thenDo (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).weaken (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_5, hs5_nu]
      exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc6
      refine ⟨4, 8, s6, r06, ?_, hdone, hd2'_abs, Or.inr (Or.inl ⟨rfl, rfl, hd2_ge⟩)⟩
      refine ⟨?_, by rw [reg6]; exact hs5_a1, ?_⟩
      · rw [pc6]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg6]; cases roleA <;> cases isPos <;> exact hs5_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s5.getReg c.nvReg).ult (s5.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc6
      obtain ⟨s7, r7, pc7, hx28_7, reg7⟩ := run_slli regs (instr_of_mem hc (g4 + 6) (.SLLI .x28 c.uReg 2) (by simp [g4Part, c, g4])) pc6 (by omega) (by decide)
      obtain ⟨s8, r8, pc8, hv_8, reg8⟩ := run_vop regs (instr_of_mem hc (g4 + 7) (c.vop c.vReg c.vReg .x28) (by simp [g4Part, c, g4])) pc7 (by omega) hvnz
      obtain ⟨s9, r9, pc9, hdout_9, reg9⟩ := run_sub regs (instr_of_mem hc (g4 + 8) (.SUB c.doutReg .x0 c.doutReg) (by simp [g4Part, c, g4])) pc8 (by omega) hdnz
      have hs9_a1 : s9.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg9 _ hd_a1.2.1, reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_a1.1, reg6, hs5_a1]
      have hs9_u : s9.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg9 _ hd_u.2.1, reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_u.1, reg6, hs5_u]
      have hs9_nu : s9.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg9 _ hd_nu.2.1, reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_nu.1, reg6, hs5_nu]
      have hs9_nv : s9.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg9 _ hd_nv.2, reg8 _ (by cases roleA <;> cases isPos <;> decide), reg7 _ hd_nv.1, reg6, hvnv_5]
      have hs9_v : s9.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        rw [reg9 _ hd_v.2.1, hv_8, reg7 _ hd_v.1, reg6, hs5_v, hx28_7, reg6, hs5_u, ofInt_slli,
          show ((2 ^ (2 : BitVec 6).toNat : Nat) : Int) = 4 by decide, mul_comm (pack u) 4]
        exact vop_pack c u v 4
      have hs9_dout : s9.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [hdout_9, show s8.getReg .x0 = 0#64 from rfl, reg8 _ (by cases roleA <;> cases isPos <;> decide),
          reg7 _ hd_dout.1, reg6, hs5_dout, ofInt_neg]
      have r09 : GuardedRunsLE regs image s0 s9 11 11 :=
        (((r06.thenDo r7).thenDo r8).thenDo r9).weaken (by omega) (by omega)
      have h62 : (2^35 : Int) < 2^62 := by norm_num
      obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 4) (by omega)
        (instr_of_mem hc (g4 + 9) (.BLT .x0 c.doutReg (off13 (g4 + 9) c.idxAlt)) (by simp [g4Part, c, g4]))
        (instr_of_mem hc (g4 + 10) (.SUB c.doutReg .x0 c.doutReg) (by simp [g4Part, c, g4]))
        (instr_of_mem hc (g4 + 11) (.JAL .x0 (off21 (g4 + 11) c.idxSame)) (by simp [g4Part, c, g4]))
        pc9 hs9_a1 hs9_u hs9_v hs9_nu hs9_nv hs9_dout (by linarith)
      by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
      · obtain ⟨s10, r10, hinv⟩ := halt hneg
        refine ⟨4, !isPos, 12, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
        cases isPos <;> simp <;> linarith
      · obtain ⟨s10, r10, hinv⟩ := hsame hneg
        refine ⟨4, isPos, 14, s10, (r09.thenDo r10).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
        cases isPos <;> simp <;> linarith

/-- Shared `g3..div` entry (`q ≥ 3`), starting at `pcOf c.idxG3` with `x28 = 4*nu`, `dout = d2 - 4*nu`.
Used by BOTH `step_loop_one` and `step_R0`! -/
theorem step_g3_all {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hpc : s.pc = pcOf (stateCfg roleA isPos).idxG3)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hu : s.getReg (stateCfg roleA isPos).uReg = BitVec.ofInt 64 (pack u))
    (hv : s.getReg (stateCfg roleA isPos).vReg = BitVec.ofInt 64 (pack v))
    (hnu : s.getReg (stateCfg roleA isPos).nuReg = BitVec.ofInt 64 u.norm)
    (hnv : s.getReg (stateCfg roleA isPos).nvReg = BitVec.ofInt 64 v.norm)
    (hd2 : s.getReg (stateCfg roleA isPos).dinReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v)))
    (hx28 : s.getReg .x28 = BitVec.ofInt 64 (4 * u.norm))
    (hdout : s.getReg (stateCfg roleA isPos).doutReg = BitVec.ofInt 64 ((stateCfg roleA isPos).sgn * (2 * u.dot v) - 4 * u.norm))
    (hnu1 : 1 ≤ u.norm) (hnu_lt : u.norm < 2^35) (hnv_lt : v.norm < 2^35)
    (hd2_ge : 5 * u.norm ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_lt : (stateCfg roleA isPos).sgn * (2 * u.dot v) < 2^36) :
    G3Result regs roleA isPos u v outBase s := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set g3 := c.idxG3
  have hg3 : g3 < 450 := by cases roleA <;> cases isPos <;> decide
  have hg4 : c.idxG4 < 500 := by cases roleA <;> cases isPos <;> decide
  have hexu : c.idxExitU < 500 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_g3 roleA isPos
  obtain ⟨s1, r1, pc1, hx29_1, reg1⟩ := run_sub regs (instr_of_mem hc g3 (.SUB .x29 .x28 c.nuReg) (by simp [g3Part, c, g3])) hpc (by omega) (by decide)
  obtain ⟨s2, r2, pc2, reg2⟩ := run_bge regs (instr_of_mem hc (g3 + 1) (.BGE c.doutReg .x29 (off13 (g3 + 1) c.idxG4)) (by simp [g3Part, c, g3])) pc1 (by omega) hg4
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv29_1 : s1.getReg .x29 = BitVec.ofInt 64 (3 * u.norm) := by
    rw [hx29_1, hx28, hnu, ofInt_sub]; congr 1; ring
  have hs1_dout : s1.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
    rw [reg1 _ hd_dout.2.1, hdout]
  have hslt_iff : (s1.getReg c.doutReg).slt (s1.getReg .x29) = true ↔ d2 < 7 * u.norm := by
    rw [hs1_dout, hv29_1]
    have h63 : (2^36 : Int) + 4 * 2^35 < 2^63 := by norm_num
    rw [ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
    omega
  by_cases hge7 : 7 * u.norm ≤ d2
  · have hnot : ¬ (s1.getReg c.doutReg).slt (s1.getReg .x29) = true := by rw [hslt_iff]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc2
    exact step_g4 ((r1.thenDo r2).weaken (by omega) (by omega)) pc2
      (by rw [reg2, reg1 _ hd_a1.2.1]; exact ha1)
      (by rw [reg2, reg1 _ hd_u.2.1]; exact hu)
      (by rw [reg2, reg1 _ hd_v.2.1]; exact hv)
      (by rw [reg2, reg1 _ hd_nu.2.1]; exact hnu)
      (by rw [reg2, reg1 _ hd_nv.2.1]; exact hnv)
      (by rw [reg2, reg1 _ hd_din.2.1]; exact hd2)
      (by rw [reg2, reg1 _ (by decide)]; exact hx28)
      (by rw [reg2]; exact hv29_1)
      (by rw [reg2]; exact hs1_dout)
      hnu1 hnu_lt hnv_lt hge7 hd2_lt
  · have hlt7 : d2 < 7 * u.norm := by omega
    have hslt : (s1.getReg c.doutReg).slt (s1.getReg .x29) = true := hslt_iff.mpr hlt7
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc2
    obtain ⟨s3, r3, pc3, hx28_3, reg3⟩ := run_add regs (instr_of_mem hc (g3 + 2) (.ADD .x28 c.doutReg c.nuReg) (by simp [g3Part, c, g3])) pc2 (by omega) (by decide)
    obtain ⟨s4, r4, pc4, hdout_4, reg4⟩ := run_sub regs (instr_of_mem hc (g3 + 3) (.SUB c.doutReg .x29 .x28) (by simp [g3Part, c, g3])) pc3 (by omega) hdnz
    obtain ⟨s5, r5, pc5, hx29_5, reg5⟩ := run_slli regs (instr_of_mem hc (g3 + 4) (.SLLI .x29 .x28 1) (by simp [g3Part, c, g3])) pc4 (by omega) (by decide)
    obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (instr_of_mem hc (g3 + 5) (.ADD .x29 .x29 .x28) (by simp [g3Part, c, g3])) pc5 (by omega) (by decide)
    obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (instr_of_mem hc (g3 + 6) (.SUB c.nvReg c.nvReg .x29) (by simp [g3Part, c, g3])) pc6 (by omega) hnvnz
    obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (instr_of_mem hc (g3 + 7) (.BGEU c.nvReg c.nuReg (off13 (g3 + 7) c.idxExitU)) (by simp [g3Part, c, g3])) pc7 (by omega) hexu
    set v' := v.subMul (c.sgn * 3) u
    have hsq : c.sgn ^ 2 = 1 := by cases roleA <;> cases isPos <;> decide
    have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 6 * u.norm := by
      dsimp only [v', d2]; rw [d2_subMul]; nlinarith
    have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
      have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
      rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
      constructor <;> linarith
    have hnv'_eq : v'.norm = v.norm - 3 * (d2 - 3 * u.norm) := by
      dsimp only [v', d2]; rw [Vec2.norm_subMul]; nlinarith
    have hnv'_le : v'.norm ≤ v.norm := by linarith
    have hv28_3 : s3.getReg .x28 = BitVec.ofInt 64 (d2 - 3 * u.norm) := by
      rw [hx28_3, reg2, reg2, hs1_dout, reg1 _ hd_nu.2.1, hnu, ofInt_add]; congr 1; ring
    have hvdout_4 : s4.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [hdout_4, reg3 _ (by decide), reg2, hv29_1, hv28_3, ofInt_sub, hd2'_eq]; congr 1; ring
    have hv29_5 : s5.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 3 * u.norm)) := by
      rw [hx29_5, reg4 _ hd_dout.1.symm, hv28_3, ofInt_slli]; congr 1; norm_num; ring
    have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (3 * (d2 - 3 * u.norm)) := by
      rw [hx29_6, hv29_5, reg5 _ (by decide), reg4 _ hd_dout.1.symm, hv28_3, ofInt_add]; congr 1; ring
    have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
      rw [hnv_7, reg6 _ hd_nv.2.1, reg5 _ hd_nv.2.1, reg4 _ hd_nv.2.2, reg3 _ hd_nv.1,
        reg2, reg1 _ hd_nv.2.1, hnv, hv29_6, ofInt_sub, hnv'_eq]
    have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
      rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.1, reg5 _ hd_nu.2.1, reg4 _ hd_nu.2.2.1,
        reg3 _ hd_nu.1, reg2, reg1 _ hd_nu.2.1, hnu]
    have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
      rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.1, reg5 _ hd_a1.2.1, reg4 _ hd_a1.2.2.1,
        reg3 _ hd_a1.1, reg2, reg1 _ hd_a1.2.1, ha1]
    have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
      rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.1, reg5 _ hd_u.2.1, reg4 _ hd_u.2.2.1,
        reg3 _ hd_u.1, reg2, reg1 _ hd_u.2.1, hu]
    have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
      rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.1, reg5 _ hd_v.2.1, reg4 _ hd_v.2.2.1,
        reg3 _ hd_v.1, reg2, reg1 _ hd_v.2.1, hv]
    have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
      rw [reg7 _ hd_dout.2.2, reg6 _ hd_dout.2.1, reg5 _ hd_dout.2.1, hvdout_4]
    have r08 : GuardedRunsLE regs image s s8 8 8 :=
      (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).weaken
        (by omega) (by omega)
    have h64 : (2^35 : Int) < 2^64 := by norm_num
    have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
      rw [hvnv_7, hs7_nu]
      exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
    by_cases hdone : u.norm ≤ v'.norm
    · left
      have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
      refine ⟨3, 8, s8, r08, ?_, hdone, hd2'_abs, Or.inl ⟨rfl, rfl, hd2_ge⟩⟩
      refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
      · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
    · right
      have hlt : v'.norm < u.norm := by omega
      have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
      simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
      obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (instr_of_mem hc (g3 + 8) (.SLLI .x29 c.uReg 1) (by simp [g3Part, c, g3])) pc8 (by omega) (by decide)
      obtain ⟨s10, r10, pc10, hx29_10, reg10⟩ := run_add regs (instr_of_mem hc (g3 + 9) (.ADD .x29 .x29 c.uReg) (by simp [g3Part, c, g3])) pc9 (by omega) (by decide)
      obtain ⟨s11, r11, pc11, hv_11, reg11⟩ := run_vop regs (instr_of_mem hc (g3 + 10) (c.vop c.vReg c.vReg .x29) (by simp [g3Part, c, g3])) pc10 (by omega) hvnz
      have hs11_a1 : s11.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_a1.2.1, reg9 _ hd_a1.2.1, reg8, hs7_a1]
      have hs11_u : s11.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_u.2.1, reg9 _ hd_u.2.1, reg8, hs7_u]
      have hs11_nu : s11.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nu.2.1, reg9 _ hd_nu.2.1, reg8, hs7_nu]
      have hs11_nv : s11.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_nv.2.1, reg9 _ hd_nv.2.1, reg8, hvnv_7]
      have hs11_dout : s11.getReg c.doutReg = BitVec.ofInt 64 (-(c.sgn * (2 * u.dot v'))) := by
        rw [reg11 _ (by cases roleA <;> cases isPos <;> decide), reg10 _ hd_dout.2.1, reg9 _ hd_dout.2.1, reg8, hs7_dout]
      have hs11_v : s11.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
        have hv10 : s10.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
          rw [reg10 _ hd_v.2.1, reg9 _ hd_v.2.1, reg8, hs7_v]
        have hx29_v : s10.getReg .x29 = BitVec.ofInt 64 (3 * pack u) := by
          rw [hx29_10, hx29_9, reg9 _ hd_u.2.1, reg8, hs7_u, ofInt_slli, ofInt_add]; congr 1; norm_num; ring
        rw [hv_11, hv10, hx29_v]; exact vop_pack c u v 3
      have r011 : GuardedRunsLE regs image s s11 11 11 :=
        (((r08.thenDo r9).thenDo r10).thenDo r11).weaken (by omega) (by omega)
      have h62 : (2^35 : Int) < 2^62 := by norm_num
      obtain ⟨halt, hsame⟩ := finish_sign_tail (roleA := roleA) (isPos := isPos) (q := 3) (by omega)
        (instr_of_mem hc (g3 + 11) (.BLT .x0 c.doutReg (off13 (g3 + 11) c.idxAlt)) (by simp [g3Part, c, g3]))
        (instr_of_mem hc (g3 + 12) (.SUB c.doutReg .x0 c.doutReg) (by simp [g3Part, c, g3]))
        (instr_of_mem hc (g3 + 13) (.JAL .x0 (off21 (g3 + 13) c.idxSame)) (by simp [g3Part, c, g3]))
        pc11 hs11_a1 hs11_u hs11_v hs11_nu hs11_nv hs11_dout (by linarith)
      by_cases hneg : 0 < -(c.sgn * (2 * u.dot v'))
      · obtain ⟨s12, r12, hinv⟩ := halt hneg
        refine ⟨3, !isPos, 12, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
          Or.inl ⟨rfl, rfl, rfl, hlt7⟩⟩
        cases isPos <;> simp <;> linarith
      · obtain ⟨s12, r12, hinv⟩ := hsame hneg
        refine ⟨3, isPos, 14, s12, (r011.thenDo r12).weaken (by omega) (by omega), hinv, hlt, hd2'_abs, ?_,
          Or.inr (Or.inl ⟨rfl, rfl, rfl, hlt7⟩)⟩
        cases isPos <;> simp <;> linarith

/-- Complete outcome of executing one main loop iteration from `LoopInv roleA isPos u v outBase s`. -/
def LoopStepResult (regs : MemoryRegions) (roleA isPos : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop :=
  let c := stateCfg roleA isPos
  (∃ s', GuardedRunsLE regs image s s' 5 5 ∧ ExitInv roleA u outBase s' ∧
    |2 * u.dot v| ≤ 3 * u.norm)
  ∨
  (∃ (q : Int) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧ ExitInv roleA u outBase s' ∧
    u.norm ≤ (v.subMul (c.sgn * q) u).norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    ((q = 2 ∧ tc = 8  ∧ 3 * u.norm < c.sgn * (2 * u.dot v)) ∨
     (q = 3 ∧ tc = 11 ∧ 5 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 4 ∧ tc = 11 ∧ 7 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (q = 5 ∧ tc = 15 ∧ 9 * u.norm ≤ c.sgn * (2 * u.dot v)) ∨
     (6 ≤ q ∧ tc = 21 ∧ (2 * q - 1) * u.norm ≤ c.sgn * (2 * u.dot v))))
  ∨
  (∃ (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧ tc ≤ 12 ∧
    ExitInv (!roleA) (v.subMul (c.sgn * 2) u) outBase s' ∧
    (v.subMul (c.sgn * 2) u).norm < u.norm ∧
    3 * u.norm < c.sgn * (2 * u.dot v) ∧
    c.sgn * (2 * u.dot (v.subMul (c.sgn * 2) u)) ≤ 0)
  ∨
  (∃ (q : Int) (nextPos : Bool) (tc : Nat) (s' : State),
    GuardedRunsLE regs image s s' tc tc ∧
    LoopInv (!roleA) nextPos (v.subMul (c.sgn * q) u) u outBase s' ∧
    (v.subMul (c.sgn * q) u).norm < u.norm ∧
    |2 * u.dot (v.subMul (c.sgn * q) u)| ≤ u.norm ∧
    (if nextPos == isPos then 0 ≤ c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u))
     else c.sgn * (2 * u.dot (v.subMul (c.sgn * q) u)) < 0) ∧
    ((q = 2 ∧ nextPos = isPos  ∧ tc = 11 ∧ 0 < c.sgn * (2 * u.dot (v.subMul (c.sgn * 2) u)) ∧ c.sgn * (2 * u.dot v) < 5 * u.norm) ∨
     (q = 3 ∧ nextPos = !isPos ∧ tc = 15 ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∨
     (q = 3 ∧ nextPos = isPos  ∧ tc = 17 ∧ c.sgn * (2 * u.dot v) < 7 * u.norm) ∨
     (q = 4 ∧ nextPos = !isPos ∧ tc = 15) ∨
     (q = 4 ∧ nextPos = isPos  ∧ tc = 17) ∨
     (q = 5 ∧ nextPos = !isPos ∧ tc = 19) ∨
     (q = 5 ∧ nextPos = isPos  ∧ tc = 21) ∨
     (6 ≤ q ∧ nextPos = !isPos ∧ tc = 26) ∨
     (6 ≤ q ∧ nextPos = isPos  ∧ tc = 28)))

/-- Execute one iteration of the 4-state binary-split SWAR Gauss loop! -/
theorem step_loop_one {regs : MemoryRegions} {roleA isPos : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hinv : LoopInv roleA isPos u v outBase s)
    (hnu1 : 1 ≤ u.norm) (hlt_uv : u.norm < v.norm) (hnv_lt : v.norm < 2^35)
    (hd2_nn : 0 ≤ (stateCfg roleA isPos).sgn * (2 * u.dot v))
    (hd2_nv : (stateCfg roleA isPos).sgn * (2 * u.dot v) ≤ v.norm) :
    LoopStepResult regs roleA isPos u v outBase s := by
  set c := stateCfg roleA isPos
  set d2 := c.sgn * (2 * u.dot v)
  set m := c.idxMain
  have hm_lt : m < 450 := by cases roleA <;> cases isPos <;> decide
  have hg3_lt : c.idxG3 < 500 := by cases roleA <;> cases isPos <;> decide
  have hexu_lt : c.idxExitU < 500 := by cases roleA <;> cases isPos <;> decide
  have hexv_lt : c.idxExitV < 500 := by cases roleA <;> cases isPos <;> decide
  have hsame_lt : c.idxSame < 500 := by cases roleA <;> cases isPos <;> decide
  have hdnz : c.doutReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hvnz : c.vReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hnvnz : c.nvReg ≠ .x0 := by cases roleA <;> cases isPos <;> decide
  have hc := check_main roleA isPos
  have hmem_base : ∀ p ∈ ([
      (m + 0,  Instr.SLLI .x28 c.nuReg 2),
      (m + 1,  Instr.SUB  c.doutReg c.dinReg .x28),
      (m + 2,  Instr.BGE  c.doutReg c.nuReg (off13 (m + 2) c.idxG3)),
      (m + 3,  Instr.ADD  .x29 c.doutReg c.nuReg),
      (m + 4,  Instr.BGE  .x0 .x29 (off13 (m + 4) c.idxExitU)),
      (m + 5,  Instr.ADD  .x29 c.dinReg c.doutReg),
      (m + 6,  Instr.SUB  c.nvReg c.nvReg .x29),
      (m + 7,  Instr.BGEU c.nvReg c.nuReg (off13 (m + 7) c.idxExitU)),
      (m + 8,  Instr.SLLI .x29 c.uReg 1),
      (m + 9,  c.vop c.vReg c.vReg .x29)] : List (Nat × Instr)),
      instrMatches p.1 p.2 = true := by
    intro p hp
    apply instrMatches_of_mem hc
    unfold mainInstrs
    split <;> [exact List.mem_append_left _ hp; (split <;> exact List.mem_append_left _ hp)]
  have hpc0 : s.pc = pcOf m := hinv.pc
  obtain ⟨s1, r1, pc1, hx28_1, reg1⟩ := run_slli regs (hmem_base (m + 0, .SLLI .x28 c.nuReg 2) (by simp)) hpc0 (by omega) (by decide)
  obtain ⟨s2, r2, pc2, hdout_2, reg2⟩ := run_sub regs (hmem_base (m + 1, .SUB c.doutReg c.dinReg .x28) (by simp)) pc1 (by omega) hdnz
  obtain ⟨s3, r3, pc3, reg3⟩ := run_bge regs (hmem_base (m + 2, .BGE c.doutReg c.nuReg (off13 (m + 2) c.idxG3)) (by simp)) pc2 (by omega) hg3_lt
  have hd_u : c.uReg ≠ .x28 ∧ c.uReg ≠ .x29 ∧ c.uReg ≠ c.doutReg ∧ c.uReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_v : c.vReg ≠ .x28 ∧ c.vReg ≠ .x29 ∧ c.vReg ≠ c.doutReg ∧ c.vReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nu : c.nuReg ≠ .x28 ∧ c.nuReg ≠ .x29 ∧ c.nuReg ≠ c.doutReg ∧ c.nuReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_nv : c.nvReg ≠ .x28 ∧ c.nvReg ≠ .x29 ∧ c.nvReg ≠ c.doutReg := by cases roleA <;> cases isPos <;> decide
  have hd_din : c.dinReg ≠ .x28 ∧ c.dinReg ≠ .x29 ∧ c.dinReg ≠ c.doutReg ∧ c.dinReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_dout : c.doutReg ≠ .x28 ∧ c.doutReg ≠ .x29 ∧ c.doutReg ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hd_a1 : Reg.x11 ≠ Reg.x28 ∧ Reg.x11 ≠ Reg.x29 ∧ Reg.x11 ≠ c.doutReg ∧ Reg.x11 ≠ c.nvReg := by cases roleA <;> cases isPos <;> decide
  have hv28_1 : s1.getReg .x28 = BitVec.ofInt 64 (4 * u.norm) := by
    rw [hx28_1, hinv.nu, ofInt_slli]; congr 1; norm_num; ring
  have hvdout_2 : s2.getReg c.doutReg = BitVec.ofInt 64 (d2 - 4 * u.norm) := by
    rw [hdout_2, reg1 _ hd_din.1, hinv.d2, hv28_1, ofInt_sub]
  have hs2_nu : s2.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
    rw [reg2 _ hd_nu.2.2.1, reg1 _ hd_nu.1, hinv.nu]
  have h63 : (4 : Int) * 2^35 + 2^35 < 2^63 := by norm_num
  have hslt_g3 : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true ↔ d2 < 5 * u.norm := by
    rw [hvdout_2, hs2_nu]
    rw [ofInt_slt_iff (by linarith) (by linarith) (by linarith) (by linarith)]
    omega
  have r03 : GuardedRunsLE regs image s s3 3 3 := ((r1.thenDo r2).thenDo r3).weaken (by omega) (by omega)
  by_cases hge5 : 5 * u.norm ≤ d2
  · have hnot : ¬ (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := by rw [hslt_g3]; omega
    simp only [hnot, not_false_eq_true, ↓reduceIte] at pc3
    have hg3 := step_g3_all (regs := regs) (roleA := roleA) (isPos := isPos) (u := u) (v := v) (outBase := outBase)
      pc3
      (by rw [reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1]; exact hinv.a1)
      (by rw [reg3, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1]; exact hinv.up)
      (by rw [reg3, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1]; exact hinv.vp)
      (by rw [reg3]; exact hs2_nu)
      (by rw [reg3, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1]; exact hinv.nv)
      (by rw [reg3, reg2 _ hd_din.2.2.1, reg1 _ hd_din.1]; exact hinv.d2)
      (by rw [reg3, reg2 _ hd_dout.1.symm]; exact hv28_1)
      (by rw [reg3]; exact hvdout_2)
      hnu1 (by linarith) hnv_lt hge5 (by linarith)
    rcases hg3 with ⟨q, tc, s', rg3, hex, hge, habs, hcases⟩ | ⟨q, np, tc, s', rg3, hinv', hlt', habs, hsign, hcases⟩
    · right; left
      refine ⟨q, 3 + tc, s', (r03.thenDo rg3).weaken (by omega) (by omega), hex, hge, habs, ?_⟩
      rcases hcases with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨hq6, rfl, h1⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, h1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq6, rfl, h1⟩)))
    · right; right; right
      refine ⟨q, np, 3 + tc, s', (r03.thenDo rg3).weaken (by omega) (by omega), hinv', hlt', habs, hsign, ?_⟩
      rcases hcases with ⟨rfl, rfl, rfl, hlt7⟩ | ⟨rfl, rfl, rfl, hlt7⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, hlt7⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hlt7⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq6, rfl, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq6, rfl, rfl⟩)))))))
  · have hlt5 : d2 < 5 * u.norm := by omega
    have hslt : (s2.getReg c.doutReg).slt (s2.getReg c.nuReg) = true := hslt_g3.mpr hlt5
    simp only [hslt, not_true_eq_false, ↓reduceIte] at pc3
    obtain ⟨s4, r4, pc4, hx29_4, reg4⟩ := run_add regs (hmem_base (m + 3, .ADD .x29 c.doutReg c.nuReg) (by simp)) pc3 (by omega) (by decide)
    obtain ⟨s5, r5, pc5, reg5⟩ := run_bge regs (hmem_base (m + 4, .BGE .x0 .x29 (off13 (m + 4) c.idxExitU)) (by simp)) pc4 (by omega) hexu_lt
    have hv29_4 : s4.getReg .x29 = BitVec.ofInt 64 (d2 - 3 * u.norm) := by
      rw [hx29_4, reg3, reg3, hvdout_2, hs2_nu, ofInt_add]; congr 1; ring
    have hslt_ex : (s4.getReg .x0).slt (s4.getReg .x29) = true ↔ 3 * u.norm < d2 := by
      rw [show s4.getReg .x0 = BitVec.ofInt 64 0 from rfl, hv29_4]
      rw [ofInt_slt_iff (by norm_num) (by norm_num) (by linarith) (by linarith)]
      omega
    have r05 : GuardedRunsLE regs image s s5 5 5 := ((r03.thenDo r4).thenDo r5).weaken (by omega) (by omega)
    by_cases hle3 : d2 ≤ 3 * u.norm
    · left
      have hnot : ¬ (s4.getReg .x0).slt (s4.getReg .x29) = true := by rw [hslt_ex]; omega
      simp only [hnot, not_false_eq_true, ↓reduceIte] at pc5
      have habs_le3 : |2 * u.dot v| ≤ 3 * u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v| = |d2| by dsimp only [d2]; rw [abs_mul c.sgn, h1, one_mul], abs_of_nonneg hd2_nn]
        exact hle3
      refine ⟨s5, r05, ?_, habs_le3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pc5]; congr 1; cases roleA <;> cases isPos <;> rfl
      · rw [reg5, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1]; exact hinv.a1
      · cases roleA <;> cases isPos <;>
          (rw [reg5, reg4 _ (by decide), reg3, reg2 _ (by decide), reg1 _ (by decide)]; exact hinv.up)
    · have hgt3 : 3 * u.norm < d2 := by omega
      have hslt3 : (s4.getReg .x0).slt (s4.getReg .x29) = true := hslt_ex.mpr hgt3
      simp only [hslt3, not_true_eq_false, ↓reduceIte] at pc5
      obtain ⟨s6, r6, pc6, hx29_6, reg6⟩ := run_add regs (hmem_base (m + 5, .ADD .x29 c.dinReg c.doutReg) (by simp)) pc5 (by omega) (by decide)
      obtain ⟨s7, r7, pc7, hnv_7, reg7⟩ := run_sub regs (hmem_base (m + 6, .SUB c.nvReg c.nvReg .x29) (by simp)) pc6 (by omega) hnvnz
      obtain ⟨s8, r8, pc8, reg8⟩ := run_bgeu regs (hmem_base (m + 7, .BGEU c.nvReg c.nuReg (off13 (m + 7) c.idxExitU)) (by simp)) pc7 (by omega) hexu_lt
      set v' := v.subMul (c.sgn * 2) u
      have hsq : c.sgn ^ 2 = 1 := by cases roleA <;> cases isPos <;> decide
      have hd2'_eq : c.sgn * (2 * u.dot v') = d2 - 4 * u.norm := by
        dsimp only [v', d2]; rw [d2_subMul]; nlinarith
      have hd2'_abs : |2 * u.dot v'| ≤ u.norm := by
        have h1 : |c.sgn| = 1 := by cases roleA <;> cases isPos <;> decide
        rw [show |2 * u.dot v'| = |c.sgn * (2 * u.dot v')| by rw [abs_mul c.sgn, h1, one_mul], hd2'_eq, abs_le]
        constructor <;> linarith
      have hnv'_eq : v'.norm = v.norm - 2 * (d2 - 2 * u.norm) := by
        dsimp only [v', d2]; rw [Vec2.norm_subMul]; nlinarith
      have hnv'_le : v'.norm ≤ v.norm := by linarith
      have hv29_6 : s6.getReg .x29 = BitVec.ofInt 64 (2 * (d2 - 2 * u.norm)) := by
        rw [hx29_6, reg5, reg5, reg4 _ hd_din.2.1, reg3, reg2 _ hd_din.2.2.1, reg1 _ hd_din.1,
          hinv.d2, reg4 _ hd_dout.2.1, reg3, hvdout_2, ofInt_add]
        congr 1; ring
      have hvnv_7 : s7.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
        rw [hnv_7, reg6 _ hd_nv.2.1, reg5, reg4 _ hd_nv.2.1, reg3, reg2 _ hd_nv.2.2, reg1 _ hd_nv.1,
          hinv.nv, hv29_6, ofInt_sub, hnv'_eq]
      have hs7_nu : s7.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
        rw [reg7 _ hd_nu.2.2.2, reg6 _ hd_nu.2.1, reg5, reg4 _ hd_nu.2.1, reg3, hs2_nu]
      have hs7_a1 : s7.getReg .x11 = BitVec.ofNat 64 outBase := by
        rw [reg7 _ hd_a1.2.2.2, reg6 _ hd_a1.2.1, reg5, reg4 _ hd_a1.2.1, reg3, reg2 _ hd_a1.2.2.1, reg1 _ hd_a1.1, hinv.a1]
      have hs7_u : s7.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
        rw [reg7 _ hd_u.2.2.2, reg6 _ hd_u.2.1, reg5, reg4 _ hd_u.2.1, reg3, reg2 _ hd_u.2.2.1, reg1 _ hd_u.1, hinv.up]
      have hs7_v : s7.getReg c.vReg = BitVec.ofInt 64 (pack v) := by
        rw [reg7 _ hd_v.2.2.2, reg6 _ hd_v.2.1, reg5, reg4 _ hd_v.2.1, reg3, reg2 _ hd_v.2.2.1, reg1 _ hd_v.1, hinv.vp]
      have hs7_dout : s7.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
        rw [reg7 _ hd_dout.2.2, reg6 _ hd_dout.2.1, reg5, reg4 _ hd_dout.2.1, reg3, hvdout_2, hd2'_eq]
      have r08 : GuardedRunsLE regs image s s8 8 8 :=
        (((r05.thenDo r6).thenDo r7).thenDo r8).weaken (by omega) (by omega)
      have h64 : (2^35 : Int) < 2^64 := by norm_num
      have hult_iff : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true ↔ v'.norm < u.norm := by
        rw [hvnv_7, hs7_nu]
        exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
      by_cases hdone : u.norm ≤ v'.norm
      · right; left
        have hnot : ¬ (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := by rw [hult_iff]; omega
        simp only [hnot, not_false_eq_true, ↓reduceIte] at pc8
        refine ⟨2, 8, s8, r08, ?_, hdone, hd2'_abs, Or.inl ⟨rfl, rfl, hgt3⟩⟩
        refine ⟨?_, by rw [reg8]; exact hs7_a1, ?_⟩
        · rw [pc8]; congr 1; cases roleA <;> cases isPos <;> rfl
        · rw [reg8]; cases roleA <;> cases isPos <;> exact hs7_u
      · have hlt : v'.norm < u.norm := by omega
        have hult : (s7.getReg c.nvReg).ult (s7.getReg c.nuReg) = true := hult_iff.mpr hlt
        simp only [hult, not_true_eq_false, ↓reduceIte] at pc8
        obtain ⟨s9, r9, pc9, hx29_9, reg9⟩ := run_slli regs (hmem_base (m + 8, .SLLI .x29 c.uReg 1) (by simp)) pc8 (by omega) (by decide)
        obtain ⟨s10, r10, pc10, hv_10, reg10⟩ := run_vop regs (hmem_base (m + 9, c.vop c.vReg c.vReg .x29) (by simp)) pc9 (by omega) hvnz
        have hs10_a1 : s10.getReg .x11 = BitVec.ofNat 64 outBase := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_a1.2.1, reg8, hs7_a1]
        have hs10_u : s10.getReg c.uReg = BitVec.ofInt 64 (pack u) := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_u.2.1, reg8, hs7_u]
        have hs10_nu : s10.getReg c.nuReg = BitVec.ofInt 64 u.norm := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nu.2.1, reg8, hs7_nu]
        have hs10_nv : s10.getReg c.nvReg = BitVec.ofInt 64 v'.norm := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_nv.2.1, reg8, hvnv_7]
        have hs10_dout : s10.getReg c.doutReg = BitVec.ofInt 64 (c.sgn * (2 * u.dot v')) := by
          rw [reg10 _ (by cases roleA <;> cases isPos <;> decide), reg9 _ hd_dout.2.1, reg8, hs7_dout]
        have hs10_v : s10.getReg c.vReg = BitVec.ofInt 64 (pack v') := by
          rw [hv_10, reg9 _ hd_v.2.1, reg8, hs7_v, hx29_9, reg8, hs7_u, ofInt_slli,
            show ((2 ^ (1 : BitVec 6).toNat : Nat) : Int) = 2 by decide, mul_comm (pack u) 2]
          exact vop_pack c u v 2
        have r010 : GuardedRunsLE regs image s s10 10 10 :=
          ((r08.thenDo r9).thenDo r10).weaken (by omega) (by omega)
        have hslt_q2 : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true ↔ 0 < c.sgn * (2 * u.dot v') := by
          rw [show s10.getReg .x0 = BitVec.ofInt 64 0 from rfl, hs10_dout]
          have hlo : -(2^63 : Int) ≤ c.sgn * (2 * u.dot v') := by linarith [(abs_le.mp hd2'_abs).1, (abs_le.mp hd2'_abs).2, hd2'_eq]
          have hhi : c.sgn * (2 * u.dot v') < 2^63 := by linarith [(abs_le.mp hd2'_abs).1, (abs_le.mp hd2'_abs).2, hd2'_eq]
          exact ofInt_slt_iff (by norm_num) (by norm_num) hlo hhi
        have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
        -- Split on the 3 layout variants (`fallToSame`: A_pos/A_neg, `fallToExitV`: B_pos, else: B_neg)
        have htail_same : ∀ (s11 : State),
            GuardedRunsLE regs image s s11 11 11 →
            s11.pc = pcOf c.idxSame →
            (∀ r, s11.getReg r = s10.getReg r) →
            0 < c.sgn * (2 * u.dot v') →
            LoopStepResult regs roleA isPos u v outBase s := by
          intro s11 r011 pc11 reg11 hpos
          right; right; right
          refine ⟨2, isPos, 11, s11, r011, ?_, hlt, hd2'_abs, by cases isPos <;> simp <;> linarith,
            Or.inl ⟨rfl, rfl, rfl, hpos, hlt5⟩⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pc11]; congr 1; cases roleA <;> cases isPos <;> rfl
          · rw [reg11]; exact hs10_a1
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_v
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_u
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_nv
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_nu
          · rw [reg11]
            have hsign_same : (stateCfg (!roleA) isPos).sgn = c.sgn := by cases roleA <;> cases isPos <;> rfl
            have hreg_eq : (stateCfg (!roleA) isPos).dinReg = c.doutReg := by cases roleA <;> cases isPos <;> rfl
            rw [hreg_eq, hsign_same, hcomm, hs10_dout]
        have htail_exitV : ∀ (tc : Nat) (s11 : State),
            GuardedRunsLE regs image s s11 tc tc →
            tc ≤ 12 →
            s11.pc = pcOf c.idxExitV →
            (∀ r, s11.getReg r = s10.getReg r) →
            c.sgn * (2 * u.dot v') ≤ 0 →
            LoopStepResult regs roleA isPos u v outBase s := by
          intro tc s11 r011 htc pc11 reg11 hle0
          right; right; left
          refine ⟨tc, s11, r011, htc, ?_, hlt, hgt3, hle0⟩
          refine ⟨?_, by rw [reg11]; exact hs10_a1, ?_⟩
          · rw [pc11]; congr 1; cases roleA <;> cases isPos <;> rfl
          · rw [reg11]; cases roleA <;> cases isPos <;> exact hs10_v
        cases roleA <;> cases isPos
        · -- B_neg: BLT x0, dout, idxSame (11) + JAL x0, idxExitV (12)
          have hm10 : instrMatches (m + 10) (.BLT .x0 c.doutReg (off13 (m + 10) c.idxSame)) = true := by decide
          have hm11 : instrMatches (m + 11) (.JAL .x0 (off21 (m + 11) c.idxExitV)) = true := by decide
          obtain ⟨s11, r11, pc11, reg11⟩ := run_blt regs hm10 pc10 (by omega) hsame_lt
          by_cases hpos : 0 < c.sgn * (2 * u.dot v')
          · have hbr : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := hslt_q2.mpr hpos
            simp only [hbr, ↓reduceIte] at pc11
            exact htail_same s11 ((r010.thenDo r11).weaken (by omega) (by omega)) pc11 reg11 hpos
          · have hbr : ¬ (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := by rw [hslt_q2]; exact hpos
            simp only [hbr, ↓reduceIte] at pc11
            obtain ⟨s12, r12, pc12, reg12⟩ := run_jal0 regs hm11 pc11 (by omega) hexv_lt
            exact htail_exitV 12 s12 (((r010.thenDo r11).thenDo r12).weaken (by omega) (by omega))
              (by omega) pc12 (fun r => by rw [reg12, reg11]) (by omega)
        · -- B_pos: BLT x0, dout, idxSame (11), fall-through to idxExitV (= m + 11)!
          have hm10 : instrMatches (m + 10) (.BLT .x0 c.doutReg (off13 (m + 10) c.idxSame)) = true := by decide
          obtain ⟨s11, r11, pc11, reg11⟩ := run_blt regs hm10 pc10 (by omega) hsame_lt
          by_cases hpos : 0 < c.sgn * (2 * u.dot v')
          · have hbr : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := hslt_q2.mpr hpos
            simp only [hbr, ↓reduceIte] at pc11
            exact htail_same s11 ((r010.thenDo r11).weaken (by omega) (by omega)) pc11 reg11 hpos
          · have hbr : ¬ (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := by rw [hslt_q2]; exact hpos
            simp only [hbr, ↓reduceIte] at pc11
            exact htail_exitV 11 s11 ((r010.thenDo r11).weaken (by omega) (by omega))
              (by omega) (by rw [pc11]; rfl) reg11 (by omega)
        · -- A_neg: BGE x0, dout, idxExitV (11), fall-through to idxSame (= m + 11)!
          have hm10 : instrMatches (m + 10) (.BGE .x0 c.doutReg (off13 (m + 10) c.idxExitV)) = true := by decide
          obtain ⟨s11, r11, pc11, reg11⟩ := run_bge regs hm10 pc10 (by omega) hexv_lt
          by_cases hpos : 0 < c.sgn * (2 * u.dot v')
          · have hbr : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := hslt_q2.mpr hpos
            simp only [hbr, not_true_eq_false, ↓reduceIte] at pc11
            exact htail_same s11 ((r010.thenDo r11).weaken (by omega) (by omega)) (by rw [pc11]; rfl) reg11 hpos
          · have hbr : ¬ (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := by rw [hslt_q2]; exact hpos
            simp only [hbr, not_false_eq_true, ↓reduceIte] at pc11
            exact htail_exitV 11 s11 ((r010.thenDo r11).weaken (by omega) (by omega))
              (by omega) pc11 reg11 (by omega)
        · -- A_pos: BGE x0, dout, idxExitV (11), fall-through to idxSame (= m + 11)!
          have hm10 : instrMatches (m + 10) (.BGE .x0 c.doutReg (off13 (m + 10) c.idxExitV)) = true := by decide
          obtain ⟨s11, r11, pc11, reg11⟩ := run_bge regs hm10 pc10 (by omega) hexv_lt
          by_cases hpos : 0 < c.sgn * (2 * u.dot v')
          · have hbr : (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := hslt_q2.mpr hpos
            simp only [hbr, not_true_eq_false, ↓reduceIte] at pc11
            exact htail_same s11 ((r010.thenDo r11).weaken (by omega) (by omega)) (by rw [pc11]; rfl) reg11 hpos
          · have hbr : ¬ (s10.getReg .x0).slt (s10.getReg c.doutReg) = true := by rw [hslt_q2]; exact hpos
            simp only [hbr, not_false_eq_true, ↓reduceIte] at pc11
            exact htail_exitV 11 s11 ((r010.thenDo r11).weaken (by omega) (by omega))
              (by omega) pc11 reg11 (by omega)

end HermiteSVP.Fast244
