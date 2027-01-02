import Submission.Layout
import Submission.Steps

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Immediates and word arithmetic -/

theorem word_add_word (a b : Nat) : word a + word b = word (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem signExtend12_ofNat (c : Nat) (h : c < 2048) :
    signExtend12 (BitVec.ofNat 12 c) = word c := by
  unfold signExtend12
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 12 c).toNat = c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 12 c).msb = false := by
    rw [BitVec.msb_eq_decide]; simp [h1]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h2]
  simp [BitVec.toNat_setWidth, h1]

theorem word_add_signExtend12 (a c : Nat) (h : c < 2048) :
    word a + signExtend12 (BitVec.ofNat 12 c) = word (a + c) := by
  rw [signExtend12_ofNat c h, word_add_word]

theorem signExtend13_ofNat (c : Nat) (h : c < 4096) :
    signExtend13 (BitVec.ofNat 13 c) = word c := by
  unfold signExtend13
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 13 c).toNat = c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 13 c).msb = false := by
    rw [BitVec.msb_eq_decide]; simp [h1]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false h2]
  simp [BitVec.toNat_setWidth, h1]

theorem word_add_signExtend13 (a c : Nat) (h : c < 4096) :
    word a + signExtend13 (BitVec.ofNat 13 c) = word (a + c) := by
  rw [signExtend13_ofNat c h, word_add_word]

theorem word_add_signExtend13_neg (a c : Nat) (hc : 0 < c) (hc2 : c ≤ 4096) (ha : c ≤ a)
    (ha2 : a < 2 ^ 64) :
    word a + signExtend13 (BitVec.ofInt 13 (-(c : Int))) = word (a - c) := by
  have key : (signExtend13 (BitVec.ofInt 13 (-(c : Int)))).toNat = 2 ^ 64 - c := by
    unfold signExtend13
    have h1 : (BitVec.ofInt 13 (-(c : Int))).toNat = 8192 - c := by
      rw [BitVec.toNat_ofInt]; omega
    have h2 : (BitVec.ofInt 13 (-(c : Int))).msb = true := by
      rw [BitVec.msb_eq_decide]; simp [h1]; omega
    rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, h1, if_pos h2]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, key, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem word_add_four (a : Nat) : word a + 4 = word (a + 4) :=
  (BitVec.ofNat_add a 4).symm

theorem word_shl3 (x : Nat) : word x <<< 3 = word (8 * x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word x * word 8 = word (8 * x)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem word_shl4 (x : Nat) : word x <<< 4 = word (16 * x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word x * word 16 = word (16 * x)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

theorem word_shr3 (x : Nat) (h : x < 2 ^ 64) : word x >>> 3 = word (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow]
  omega

theorem word_shr4 (x : Nat) (h : x < 2 ^ 64) : word x >>> 4 = word (x / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega : x / 16 < 18446744073709551616)]

theorem word_mul (a b : Nat) : word a * word b = word (a * b) := by
  rw [← BitVec.ofNat_mul]

/-! ## Instruction effects -/

theorem exec_ld (m : State) (rd rs : Reg) (imm : BitVec 12) :
    execInstrBr m (.LD rd rs imm) =
      (m.setReg rd (m.getMem (m.getReg rs + signExtend12 imm))).setPC (m.pc + 4) := rfl

theorem exec_sd (m : State) (rs1 rs2 : Reg) (imm : BitVec 12) :
    execInstrBr m (.SD rs1 rs2 imm) =
      (m.setMem (m.getReg rs1 + signExtend12 imm) (m.getReg rs2)).setPC (m.pc + 4) := rfl

theorem exec_addi (m : State) (rd rs : Reg) (imm : BitVec 12) :
    execInstrBr m (.ADDI rd rs imm) =
      (m.setReg rd (m.getReg rs + signExtend12 imm)).setPC (m.pc + 4) := rfl

theorem exec_add (m : State) (rd a b : Reg) :
    execInstrBr m (.ADD rd a b) = (m.setReg rd (m.getReg a + m.getReg b)).setPC (m.pc + 4) := rfl

theorem exec_mul (m : State) (rd a b : Reg) :
    execInstrBr m (.MUL rd a b) = (m.setReg rd (m.getReg a * m.getReg b)).setPC (m.pc + 4) := rfl

theorem exec_slli (m : State) (rd rs : Reg) (sh : BitVec 6) :
    execInstrBr m (.SLLI rd rs sh) =
      (m.setReg rd (m.getReg rs <<< sh.toNat)).setPC (m.pc + 4) := rfl

theorem exec_srli (m : State) (rd rs : Reg) (sh : BitVec 6) :
    execInstrBr m (.SRLI rd rs sh) =
      (m.setReg rd (m.getReg rs >>> sh.toNat)).setPC (m.pc + 4) := rfl

theorem exec_srai (m : State) (rd rs : Reg) (sh : BitVec 6) :
    execInstrBr m (.SRAI rd rs sh) =
      (m.setReg rd (BitVec.sshiftRight (m.getReg rs) sh.toNat)).setPC (m.pc + 4) := rfl

theorem exec_beq (m : State) (a b : Reg) (imm : BitVec 13) :
    execInstrBr m (.BEQ a b imm) =
      if m.getReg a == m.getReg b then m.setPC (m.pc + signExtend13 imm)
      else m.setPC (m.pc + 4) := rfl

theorem exec_bne (m : State) (a b : Reg) (imm : BitVec 13) :
    execInstrBr m (.BNE a b imm) =
      if m.getReg a != m.getReg b then m.setPC (m.pc + signExtend13 imm)
      else m.setPC (m.pc + 4) := rfl

/-- Register-writing instruction: effect on pc, registers and memory. -/
structure RegWrite (m s : State) (rd : Reg) (v : Word) : Prop where
  pc : s.pc = m.pc + 4
  dest : s.getReg rd = v
  other : ∀ x, x ≠ rd → s.getReg x = m.getReg x
  mem : ∀ a, s.getMem a = m.getMem a

theorem regWrite_of (m : State) (rd : Reg) (v : Word) (h : rd ≠ .x0) :
    RegWrite m ((m.setReg rd v).setPC (m.pc + 4)) rd v :=
  ⟨by simp, by rw [getReg_setPC, getReg_setReg_same _ _ _ h],
    fun x hx => by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ hx], fun a => by simp⟩

theorem ld_spec {regions : MemoryRegions} {image : Image} {m : State} {rd rs : Reg}
    {imm : BitVec 12} (hrd : rd ≠ .x0)
    (fetched : fetch image m = some (.base (.LD rd rs imm)))
    (permitted : regions.permits image (m.getReg rs + signExtend12 imm).toNat 8 false = true)
    (valid : accessValid (m.getReg rs + signExtend12 imm) 8 = true) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧
      RegWrite m s rd (m.getMem (m.getReg rs + signExtend12 imm)) :=
  ⟨_, step_ld fetched permitted valid, by rw [exec_ld]; exact regWrite_of _ _ _ hrd⟩

theorem addi_spec {regions : MemoryRegions} {image : Image} {m : State} {rd rs : Reg}
    {imm : BitVec 12} (hrd : rd ≠ .x0)
    (fetched : fetch image m = some (.base (.ADDI rd rs imm))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧ RegWrite m s rd (m.getReg rs + signExtend12 imm) :=
  ⟨_, step_addi fetched, by rw [exec_addi]; exact regWrite_of _ _ _ hrd⟩

theorem add_spec {regions : MemoryRegions} {image : Image} {m : State} {rd a b : Reg}
    (hrd : rd ≠ .x0) (fetched : fetch image m = some (.base (.ADD rd a b))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧ RegWrite m s rd (m.getReg a + m.getReg b) :=
  ⟨_, step_add fetched, by rw [exec_add]; exact regWrite_of _ _ _ hrd⟩

theorem mul_spec {regions : MemoryRegions} {image : Image} {m : State} {rd a b : Reg}
    (hrd : rd ≠ .x0) (fetched : fetch image m = some (.base (.MUL rd a b))) :
    ∃ s, GuardedRuns regions image m s 1 2 ∧ RegWrite m s rd (m.getReg a * m.getReg b) :=
  ⟨_, step_mul fetched, by rw [exec_mul]; exact regWrite_of _ _ _ hrd⟩

theorem slli_spec {regions : MemoryRegions} {image : Image} {m : State} {rd rs : Reg}
    {sh : BitVec 6} (hrd : rd ≠ .x0) (fetched : fetch image m = some (.base (.SLLI rd rs sh))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧ RegWrite m s rd (m.getReg rs <<< sh.toNat) :=
  ⟨_, step_slli fetched, by rw [exec_slli]; exact regWrite_of _ _ _ hrd⟩

theorem srli_spec {regions : MemoryRegions} {image : Image} {m : State} {rd rs : Reg}
    {sh : BitVec 6} (hrd : rd ≠ .x0) (fetched : fetch image m = some (.base (.SRLI rd rs sh))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧ RegWrite m s rd (m.getReg rs >>> sh.toNat) :=
  ⟨_, step_srli fetched, by rw [exec_srli]; exact regWrite_of _ _ _ hrd⟩

theorem srai_spec {regions : MemoryRegions} {image : Image} {m : State} {rd rs : Reg}
    {sh : BitVec 6} (hrd : rd ≠ .x0) (fetched : fetch image m = some (.base (.SRAI rd rs sh))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧
      RegWrite m s rd (BitVec.sshiftRight (m.getReg rs) sh.toNat) :=
  ⟨_, step_srai fetched, by rw [exec_srai]; exact regWrite_of _ _ _ hrd⟩

theorem sd_spec {regions : MemoryRegions} {image : Image} {m : State} {rs1 rs2 : Reg}
    {imm : BitVec 12}
    (fetched : fetch image m = some (.base (.SD rs1 rs2 imm)))
    (permitted : regions.permits image (m.getReg rs1 + signExtend12 imm).toNat 8 true = true)
    (valid : accessValid (m.getReg rs1 + signExtend12 imm) 8 = true) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧ s.pc = m.pc + 4 ∧
      (∀ x, s.getReg x = m.getReg x) ∧
      (∀ a, s.getMem a = if a = m.getReg rs1 + signExtend12 imm then m.getReg rs2
        else m.getMem a) :=
  ⟨_, step_sd fetched permitted valid, by rw [exec_sd]; simp, fun x => by rw [exec_sd]; simp,
    fun a => by rw [exec_sd]; rw [getMem_setPC, getMem_setMem]⟩

theorem beq_spec {regions : MemoryRegions} {image : Image} {m : State} {a b : Reg}
    {imm : BitVec 13} (fetched : fetch image m = some (.base (.BEQ a b imm))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧
      s.pc = (if m.getReg a = m.getReg b then m.pc + signExtend13 imm else m.pc + 4) ∧
      (∀ x, s.getReg x = m.getReg x) ∧ (∀ a, s.getMem a = m.getMem a) := by
  refine ⟨_, step_beq fetched, ?_, fun x => ?_, fun x => ?_⟩ <;> rw [exec_beq]
  · split <;> simp_all
  · split <;> simp
  · split <;> simp

theorem bne_spec {regions : MemoryRegions} {image : Image} {m : State} {a b : Reg}
    {imm : BitVec 13} (fetched : fetch image m = some (.base (.BNE a b imm))) :
    ∃ s, GuardedRuns regions image m s 1 1 ∧
      s.pc = (if m.getReg a = m.getReg b then m.pc + 4 else m.pc + signExtend13 imm) ∧
      (∀ x, s.getReg x = m.getReg x) ∧ (∀ a, s.getMem a = m.getMem a) := by
  refine ⟨_, step_bne fetched, ?_, fun x => ?_, fun x => ?_⟩ <;> rw [exec_bne]
  · split <;> simp_all
  · split <;> simp
  · split <;> simp

end HermiteSVP.Unrolled
