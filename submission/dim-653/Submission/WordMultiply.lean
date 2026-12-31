import Submission.WordArithmetic

namespace HermiteSVP.Lll.WordArithmetic

open RiscvZkvm.Rv64

def mulAddCarry (a b c : Word) : Word := rv64_mulhu a b+carry (a*b) c

theorem mulAddCarry_toNat (a b c : Word) :
    (mulAddCarry a b c).toNat = (rv64_mulhu a b).toNat+(carry (a*b) c).toNat := by
  have ha : a.toNat < radix := a.isLt
  have hb : b.toNat < radix := b.isLt
  have hr : 1 < radix := by decide
  have hp : a.toNat*b.toNat ≤ (radix-1)*(radix-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he := mul_exact a b
  have hc := carry_le_one (a*b) c
  have hfit : (rv64_mulhu a b).toNat+(carry (a*b) c).toNat < radix := by
    nlinarith
  rw [mulAddCarry, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hfit

theorem mulAdd_exact (a b c : Word) :
    (a*b+c).toNat+(mulAddCarry a b c).toNat*radix = a.toNat*b.toNat+c.toNat := by
  rw [mulAddCarry_toNat]
  have h1 := mul_exact a b
  have h2 := add_exact (a*b) c
  nlinarith

def mulAddBlock : List Instr := [
  .MUL .x13 .x10 .x11, .MULHU .x14 .x10 .x11,
  .ADD .x15 .x13 .x12, .SLTU .x16 .x15 .x13, .ADD .x14 .x14 .x16]

theorem mulAddBlock_registers (s : MachineState) :
    (runBlock mulAddBlock s).getReg .x15 = s.getReg .x10*s.getReg .x11+s.getReg .x12 ∧
    (runBlock mulAddBlock s).getReg .x14 =
      mulAddCarry (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) := by
  simp [runBlock, mulAddBlock, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC, mulAddCarry, carry]
  rfl

theorem mulAddBlock_exact (s : MachineState) :
    ((runBlock mulAddBlock s).getReg .x15).toNat+
      ((runBlock mulAddBlock s).getReg .x14).toNat*radix =
      (s.getReg .x10).toNat*(s.getReg .x11).toNat+(s.getReg .x12).toNat := by
  rw [(mulAddBlock_registers s).1, (mulAddBlock_registers s).2]
  exact mulAdd_exact _ _ _

theorem mulAddBlock_cycles :
    (mulAddBlock.map fun i => Riscv.instructionCycles (.base i)).sum = 7 := by
  decide

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.mulAddBlock_exact
