import RiscvMachine
import Mathlib.Tactic

/-!
Exact word arithmetic for the genuine fixed-capacity LLL backend.
The instruction blocks below use the same pinned RV64 semantics as the
challenge. This module is a primitive library, not a prefix certificate.
-/

namespace HermiteSVP.Lll.WordArithmetic

open RiscvZkvm.Rv64

def radix : Nat := 2^64

def carry (a b : Word) : Word := if (a+b).ult a then 1 else 0
def borrow (a b : Word) : Word := if a.ult b then 1 else 0

theorem carry_le_one (a b : Word) : (carry a b).toNat ≤ 1 := by
  simp only [carry]
  split <;> decide +revert

theorem add_exact (a b : Word) :
    (a+b).toNat + (carry a b).toNat * radix = a.toNat+b.toNat := by
  have ha : a.toNat < radix := a.isLt
  have hb : b.toNat < radix := b.isLt
  have hs : (a+b).toNat = (a.toNat+b.toNat) % radix := BitVec.toNat_add _ _
  have htotal : a.toNat+b.toNat < 2*radix := by omega
  by_cases hfit : a.toNat+b.toNat < radix
  · have hv : (a+b).toNat = a.toNat+b.toNat := hs.trans (Nat.mod_eq_of_lt hfit)
    have hc : ¬ (a+b).toNat < a.toNat := by omega
    have hc0 : carry a b = 0 := by
      simp only [carry, BitVec.ult_eq_decide, decide_eq_true_eq, ite_eq_right hc]
    rw [hc0, hv]
    simp
  · have hge : radix ≤ a.toNat+b.toNat := by omega
    have hsub : a.toNat+b.toNat-radix < radix := by omega
    have hv : (a+b).toNat = a.toNat+b.toNat-radix := by
      rw [hs, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    have hc : (a+b).toNat < a.toNat := by omega
    have hc1 : carry a b = 1 := by
      simp only [carry, BitVec.ult_eq_decide, decide_eq_true_eq, ite_eq_left hc]
    rw [hc1, hv]
    change a.toNat+b.toNat-radix + 1*radix = a.toNat+b.toNat
    omega

theorem borrow_le_one (a b : Word) : (borrow a b).toNat ≤ 1 := by
  simp only [borrow]
  split <;> decide +revert

theorem sub_exact (a b : Word) :
    (a-b).toNat + b.toNat = a.toNat+(borrow a b).toNat*radix := by
  have ha : a.toNat < radix := a.isLt
  have hb : b.toNat < radix := b.isLt
  have hs : (a-b).toNat = ((radix-b.toNat)+a.toNat)%radix := BitVec.toNat_sub _ _
  by_cases hborrow : a.toNat < b.toNat
  · have hb1 : borrow a b = 1 := by
      simp only [borrow, BitVec.ult_eq_decide, decide_eq_true_eq, ite_eq_left hborrow]
    have hfit : radix-b.toNat+a.toNat < radix := by omega
    rw [hb1, hs, Nat.mod_eq_of_lt hfit]
    change radix-b.toNat+a.toNat+b.toNat = a.toNat+1*radix
    omega
  · have hb0 : borrow a b = 0 := by
      simp only [borrow, BitVec.ult_eq_decide, decide_eq_true_eq, ite_eq_right hborrow]
    have hd : a.toNat-b.toNat < radix := by omega
    have he : radix-b.toNat+a.toNat = radix+(a.toNat-b.toNat) := by omega
    rw [hb0, hs, he, Nat.add_mod_left, Nat.mod_eq_of_lt hd]
    change a.toNat-b.toNat+b.toNat = a.toNat+0*radix
    omega

def adcCarry (a b c : Word) : Word := carry a b + carry (a+b) c
def sbcBorrow (a b c : Word) : Word := borrow a b + borrow (a-b) c

theorem adcCarry_toNat (a b c : Word) :
    (adcCarry a b c).toNat = (carry a b).toNat+(carry (a+b) c).toNat := by
  rw [adcCarry, BitVec.toNat_add, Nat.mod_eq_of_lt]
  have h1 := carry_le_one a b
  have h2 := carry_le_one (a+b) c
  norm_num
  omega

theorem sbcBorrow_toNat (a b c : Word) :
    (sbcBorrow a b c).toNat = (borrow a b).toNat+(borrow (a-b) c).toNat := by
  rw [sbcBorrow, BitVec.toNat_add, Nat.mod_eq_of_lt]
  have h1 := borrow_le_one a b
  have h2 := borrow_le_one (a-b) c
  norm_num
  omega

theorem adc_exact (a b c : Word) :
    (a+b+c).toNat+(adcCarry a b c).toNat*radix = a.toNat+b.toNat+c.toNat := by
  rw [adcCarry_toNat]
  have h1 := add_exact a b
  have h2 := add_exact (a+b) c
  nlinarith

theorem sbc_exact (a b c : Word) :
    (a-b-c).toNat+b.toNat+c.toNat = a.toNat+(sbcBorrow a b c).toNat*radix := by
  rw [sbcBorrow_toNat]
  have h1 := sub_exact a b
  have h2 := sub_exact (a-b) c
  nlinarith

theorem adcCarry_bit (a b c : Word) (hc : c.toNat ≤ 1) :
    (adcCarry a b c).toNat ≤ 1 := by
  have ha : a.toNat < radix := a.isLt
  have hb : b.toNat < radix := b.isLt
  have hr : 0 < radix := by decide
  have h := adc_exact a b c
  by_contra hn
  have htwo : 2 ≤ (adcCarry a b c).toNat := by omega
  nlinarith

theorem sbcBorrow_bit (a b c : Word) (hc : c.toNat ≤ 1) :
    (sbcBorrow a b c).toNat ≤ 1 := by
  have hb : b.toNat < radix := b.isLt
  have hs : (a-b-c).toNat < radix := (a-b-c).isLt
  have hr : 0 < radix := by decide
  have h := sbc_exact a b c
  by_contra hn
  have htwo : 2 ≤ (sbcBorrow a b c).toNat := by omega
  nlinarith

theorem mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = a.toNat*b.toNat/radix := by
  have ha : a.toNat < 2^64 := a.isLt
  have hb : b.toNat < 2^64 := b.isLt
  have hp : a.toNat*b.toNat < 2^128 := by
    have h := Nat.mul_lt_mul'' ha hb
    norm_num at h ⊢
    exact h
  have hq : a.toNat*b.toNat/2^64 < 2^64 := by
    apply Nat.div_lt_of_lt_mul
    norm_num at hp ⊢
    exact hp
  simp [rv64_mulhu, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, radix]
  norm_num at hp hq ⊢
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

theorem mul_exact (a b : Word) :
    (a*b).toNat + (rv64_mulhu a b).toNat*radix = a.toNat*b.toNat := by
  rw [mulhu_toNat, BitVec.toNat_mul]
  simpa only [radix, Nat.mul_comm] using Nat.mod_add_div (a.toNat*b.toNat) (2^64)

/-- Straight-line interpretation through the actual pinned instruction semantics. -/
def runBlock (code : List Instr) (s : MachineState) : MachineState :=
  code.foldl execInstrBr s

/-- Inputs a0/a1; full unsigned product in a3/a4; four modeled cycles. -/
def mulBlock : List Instr := [.MUL .x13 .x10 .x11, .MULHU .x14 .x10 .x11]

/-- Inputs a0/a1; low sum in a3 and carry in a4; two modeled cycles. -/
def addBlock : List Instr := [.ADD .x13 .x10 .x11, .SLTU .x14 .x13 .x10]

/-- Inputs a0/a1/a2; sum in a5, outgoing carry in a4. -/
def adcBlock : List Instr := [
  .ADD .x13 .x10 .x11, .SLTU .x14 .x13 .x10,
  .ADD .x15 .x13 .x12, .SLTU .x16 .x15 .x13, .ADD .x14 .x14 .x16]

/-- Inputs a0/a1/a2; difference in a5, outgoing borrow in a4. -/
def sbcBlock : List Instr := [
  .SUB .x13 .x10 .x11, .SLTU .x14 .x10 .x11,
  .SUB .x15 .x13 .x12, .SLTU .x16 .x13 .x12, .ADD .x14 .x14 .x16]

theorem adcBlock_registers (s : MachineState) :
    (runBlock adcBlock s).getReg .x15 = s.getReg .x10+s.getReg .x11+s.getReg .x12 ∧
    (runBlock adcBlock s).getReg .x14 =
      adcCarry (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) := by
  simp [runBlock, adcBlock, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, adcCarry, carry]
  rfl

theorem sbcBlock_registers (s : MachineState) :
    (runBlock sbcBlock s).getReg .x15 = s.getReg .x10-s.getReg .x11-s.getReg .x12 ∧
    (runBlock sbcBlock s).getReg .x14 =
      sbcBorrow (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) := by
  simp [runBlock, sbcBlock, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, sbcBorrow, borrow]
  rfl

theorem adcBlock_exact (s : MachineState) :
    ((runBlock adcBlock s).getReg .x15).toNat+
      ((runBlock adcBlock s).getReg .x14).toNat*radix =
      (s.getReg .x10).toNat+(s.getReg .x11).toNat+(s.getReg .x12).toNat := by
  rw [(adcBlock_registers s).1, (adcBlock_registers s).2]
  exact adc_exact _ _ _

theorem sbcBlock_exact (s : MachineState) :
    ((runBlock sbcBlock s).getReg .x15).toNat+(s.getReg .x11).toNat+(s.getReg .x12).toNat =
      (s.getReg .x10).toNat+((runBlock sbcBlock s).getReg .x14).toNat*radix := by
  rw [(sbcBlock_registers s).1, (sbcBlock_registers s).2]
  exact sbc_exact _ _ _

theorem mulBlock_registers (s : MachineState) :
    (runBlock mulBlock s).getReg .x13 = s.getReg .x10 * s.getReg .x11 ∧
    (runBlock mulBlock s).getReg .x14 = rv64_mulhu (s.getReg .x10) (s.getReg .x11) := by
  simp [runBlock, mulBlock, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC]

theorem addBlock_registers (s : MachineState) :
    (runBlock addBlock s).getReg .x13 = s.getReg .x10 + s.getReg .x11 ∧
    (runBlock addBlock s).getReg .x14 = carry (s.getReg .x10) (s.getReg .x11) := by
  simp [runBlock, addBlock, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, carry]
  rfl

theorem mulBlock_exact (s : MachineState) :
    ((runBlock mulBlock s).getReg .x13).toNat +
      ((runBlock mulBlock s).getReg .x14).toNat*radix =
      (s.getReg .x10).toNat*(s.getReg .x11).toNat := by
  rw [(mulBlock_registers s).1, (mulBlock_registers s).2]
  exact mul_exact _ _

theorem addBlock_exact (s : MachineState) :
    ((runBlock addBlock s).getReg .x13).toNat +
      ((runBlock addBlock s).getReg .x14).toNat*radix =
      (s.getReg .x10).toNat+(s.getReg .x11).toNat := by
  rw [(addBlock_registers s).1, (addBlock_registers s).2]
  exact add_exact _ _

theorem mulBlock_frame (s : MachineState) :
    (runBlock mulBlock s).mem = s.mem ∧
    (runBlock mulBlock s).pc = s.pc+8 := by
  simp [runBlock, mulBlock, execInstrBr, MachineState.setReg,
    MachineState.setPC, BitVec.add_assoc]

theorem block_cycles :
    (mulBlock.map fun i => Riscv.instructionCycles (.base i)).sum = 4 ∧
    (addBlock.map fun i => Riscv.instructionCycles (.base i)).sum = 2 := by
  decide

theorem carry_block_cycles :
    (adcBlock.map fun i => Riscv.instructionCycles (.base i)).sum = 5 ∧
    (sbcBlock.map fun i => Riscv.instructionCycles (.base i)).sum = 5 := by
  decide

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.mulBlock_exact
#print axioms HermiteSVP.Lll.WordArithmetic.addBlock_exact
#print axioms HermiteSVP.Lll.WordArithmetic.adcBlock_exact
#print axioms HermiteSVP.Lll.WordArithmetic.sbcBlock_exact
