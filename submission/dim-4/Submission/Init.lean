import Submission.Machine

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

section Init

variable {p k : Nat} (image : Image) (B : Basis k) (S a b : Nat)

theorem init_pc : (riscvDimensionInitial p image B S a b).pc = 4096 := by
  simp [riscvDimensionInitial, MachineState.setReg, Riscv.initialMachine]

theorem init_x10 : (riscvDimensionInitial p image B S a b).getReg .x10 = 2097152 := by
  simp [riscvDimensionInitial, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    DIMENSION_INPUT_BASE]

theorem init_x11 : (riscvDimensionInitial p image B S a b).getReg .x11 =
    BitVec.ofNat 64 (riscvDimensionOutputBase p k) := by
  simp [riscvDimensionInitial, dimensionRegions, MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq]

theorem init_x12 : (riscvDimensionInitial p image B S a b).getReg .x12 = BitVec.ofNat 64 k := by
  simp [riscvDimensionInitial, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq]

theorem init_mem (addr : Word) :
    (riscvDimensionInitial p image B S a b).getMem addr =
      if DIMENSION_INPUT_BASE ≤ addr.toNat ∧ addr.toNat < riscvDimensionOutputBase p k then
        dimensionInputWord p B ((addr.toNat - DIMENSION_INPUT_BASE) / 8)
      else if Riscv.dataBase image ≤ addr.toNat then
        image.dataWord (addr.toNat - Riscv.dataBase image)
      else 0 := by
  simp [riscvDimensionInitial, MachineState.getMem, MachineState.setReg]

theorem init_blank (hdata : image.data = []) (addr : Word)
    (after : riscvDimensionOutputBase p k ≤ addr.toNat) :
    (riscvDimensionInitial p image B S a b).getMem addr = 0 := by
  have outside : ¬(DIMENSION_INPUT_BASE ≤ addr.toNat ∧
      addr.toNat < riscvDimensionOutputBase p k) := fun h => (not_lt.mpr after) h.2
  have noData : ¬Riscv.dataBase image ≤ addr.toNat := by
    have : Riscv.dataBase image = 2 ^ 64 := by
      simp [Riscv.dataBase, hdata, Riscv.MEMORY_BYTES]
    rw [this]
    exact not_le.mpr addr.isLt
  rw [init_mem, ite_eq_right outside, ite_eq_right noData]

theorem init_word (hp : p ≤ 4) (hk : k ≤ p) (hip : inputLimbs p = 1) (i j : Fin k) (addr : Word)
    (haddr : addr = BitVec.ofNat 64 (2097152 + 8 * (k * i.val + j.val + 1))) :
    (riscvDimensionInitial p image B S a b).getMem addr = BitVec.ofInt 64 (B i j) := by
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hk image B S a b i j 0 (by omega)
  simp only [hip, Nat.mul_one, Nat.add_zero, signedLimb, DIMENSION_INPUT_BASE] at limb
  rw [haddr]
  exact limb

end Init

end HermiteSVP.Cramer
