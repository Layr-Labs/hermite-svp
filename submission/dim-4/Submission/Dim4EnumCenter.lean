import Submission.Dim4Bareiss
import Submission.Hermite4

/-! Complete RV64IM execution proofs for enumeration and output (`idx = 281..499`):
- `run_enum_center` (`idx = 373..455`, ≤ 12,500 steps/cycles)
- `run_try_x` (`idx = 456..499`, ≤ 350 steps/cycles)
- `run_enum_k2` / `run_enum_k3` / `run_enum_k4` (`idx = 296..347`)
- `run_lll_done_and_enum` (`idx = 281..347`, ≤ 1,620,000 steps/cycles)
- `run_write_output` (`idx = 348..369`, ≤ 200 steps/cycles)
- `run_halt_ok` (`idx = 370..372`, 3 steps/cycles)
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Signed 64-bit view of `X[0..k-1]` (and zeros on `k..3`). -/
def HasX (s : State) (sb k : Nat) (x : Fin k → Int) : Prop :=
  (∀ j : Fin k, (rdW s (xAddr sb j.val)).toInt = x j) ∧
  (∀ j : Nat, k ≤ j → j < 4 → rdW s (xAddr sb j) = 0#64)

/-- Signed 64-bit view of `BESTX[0..k-1]` (and zeros on `k..3`). -/
def HasBestX (s : State) (sb k : Nat) (x : Fin k → Int) : Prop :=
  (∀ j : Fin k, (rdW s (bestxAddr sb j.val)).toInt = x j) ∧
  (∀ j : Nat, k ≤ j → j < 4 → rdW s (bestxAddr sb j) = 0#64)

theorem bv64_sext_neg_nat (c : Nat) (hc : c ≤ 2048) :
    signExtend12 (BitVec.ofNat 12 (4096 - c)) = BitVec.ofInt 64 (-(c : Int)) := by
  apply BitVec.eq_of_toInt_eq
  rw [signExtend12, BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem bv64_add_int_small (x : Limb) (d : Int) (hd : -2048 ≤ d ∧ d < 2048)
    (hsum : -2 ^ 63 ≤ x.toInt + d ∧ x.toInt + d < 2 ^ 63) :
    (x + BitVec.ofInt 64 d).toInt = x.toInt + d := by
  have hd_eq : (BitVec.ofInt 64 d).toInt = d := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; omega
  rw [BitVec.toInt_add, hd_eq, Int.bmod]; omega

theorem bv64_sext_1 : signExtend12 (1 : BitVec 12) = 1#64 := by decide
theorem bv64_sext_2 : signExtend12 (2 : BitVec 12) = 2#64 := by decide
theorem bv64_sext_4095 : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
theorem bv64_sext_4094 : signExtend12 (4094 : BitVec 12) = BitVec.ofInt 64 (-2) := by decide

theorem toInt_of_abs_lt {w : Limb} {n : Int} (h : w.toInt = n) : w.toInt = n := h

theorem rdW_eq_of_toInt_zero {w : Limb} (h : w.toInt = 0) : w = 0#64 := by
  apply BitVec.eq_of_toInt_eq; simpa using h

theorem bv64_rdW_ne_zero {w : Limb} (h : w.toInt ≠ 0) : w ≠ 0#64 := by
  intro hz; apply h; simp [hz]

/-- Preserves `HasB`, `HasG`, `HasD`, `HasLam`, `HasX`, `HasBestX` when memory is unchanged on a region. -/
theorem HasX.of_eq {s s' : State} {sb k : Nat} {x : Fin k → Int} (h : HasX s sb k x)
    (hk : k ≤ 4) (heq : ∀ a, sb + 480 ≤ a → a < sb + 512 → rdW s' a = rdW s a) : HasX s' sb k x :=
  ⟨fun j => by rw [heq (xAddr sb j.val) (by unfold xAddr; omega) (by unfold xAddr; omega)]; exact h.1 j,
   fun j hj h4 => by rw [heq (xAddr sb j) (by unfold xAddr; omega) (by unfold xAddr; omega)]; exact h.2 j hj h4⟩

theorem HasBestX.of_eq {s s' : State} {sb k : Nat} {x : Fin k → Int} (h : HasBestX s sb k x)
    (hk : k ≤ 4) (heq : ∀ a, sb + 512 ≤ a → a < sb + 544 → rdW s' a = rdW s a) : HasBestX s' sb k x :=
  ⟨fun j => by rw [heq (bestxAddr sb j.val) (by unfold bestxAddr; omega) (by unfold bestxAddr; omega)]; exact h.1 j,
   fun j hj h4 => by rw [heq (bestxAddr sb j) (by unfold bestxAddr; omega) (by unfold bestxAddr; omega)]; exact h.2 j hj h4⟩

private theorem mem_exec_sd (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).mem = (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).mem := rfl
private theorem getReg_exec_sd (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem pc_exec_sd (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem mem_exec_ld (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_ld (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_addi (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_addi (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_add (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_add (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_mul (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_mul (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_srli (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SRLI rd rs1 sh)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_srli (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SRLI rd rs1 sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_slli (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_slli (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_srai (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SRAI rd rs1 sh)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_srai (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SRAI rd rs1 sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_xor (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.XOR rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_xor (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.XOR rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_or (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.OR rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_or (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.OR rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_sltu (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.SLTU rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_sltu (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.SLTU rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_sltiu (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SLTIU rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_sltiu (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SLTIU rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_jal (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_exec_jalr (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.JALR rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_exec_bge (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_bge (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem bv64_toInt_ofNat_lt (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
private theorem pc_bge_383_427 :
    BitVec.ofNat 64 (4096 + 4 * 383) + signExtend13 (176 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 427) := rfl
private theorem bv64_slli_lt (t n : Nat) (hn : n < 64) (ht : t * 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 t <<< n = BitVec.ofNat 64 (t * 2 ^ n) := by
  have ht' : t < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right t (Nat.two_pow_pos n)) ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht', Nat.shiftLeft_eq, Nat.mod_eq_of_lt ht]
private theorem getReg_exec_srai_ne (s : State) (rd rs1 r : Reg) (sh : BitVec 6) (h : rd ≠ r) :
    (execInstrBr s (.SRAI rd rs1 sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_jal_ne (s : State) (rd r : Reg) (imm : BitVec 21) (h : rd ≠ r) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_jalr_x0 (s : State) (rs1 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.JALR .x0 rs1 imm)).getReg r = s.getReg r := rfl
private theorem getReg_exec_jal_x0 (s : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := rfl
private theorem pc_jal_400_656 :
    BitVec.ofNat 64 (4096 + 4 * 400) + signExtend21 (1024 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 656) := rfl
private theorem pc_jal_426_383 :
    BitVec.ofNat 64 (4096 + 4 * 426) + signExtend21 (2096980 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 383) := rfl
private theorem pc_jal_450_792 :
    BitVec.ofNat 64 (4096 + 4 * 450) + signExtend21 (1368 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 792) := rfl
private theorem rdW_of_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem getReg_exec_addi_ne (s : State) (rd rs1 r : Reg) (imm : BitVec 12) (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_add_ne (s : State) (rd rs1 rs2 r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_mul_ne (s : State) (rd rs1 rs2 r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_srli_ne (s : State) (rd rs1 r : Reg) (sh : BitVec 6) (h : rd ≠ r) :
    (execInstrBr s (.SRLI rd rs1 sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_slli_ne (s : State) (rd rs1 r : Reg) (sh : BitVec 6) (h : rd ≠ r) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_ld_ne (s : State) (rd rs1 r : Reg) (off : BitVec 12) (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := gr_pc_ne h

private theorem getReg_exec_sltu_ne (s : State) (rd rs1 rs2 r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.SLTU rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_or_ne (s : State) (rd rs1 rs2 r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.OR rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_xor_ne (s : State) (rd rs1 rs2 r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.XOR rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_sltiu_ne (s : State) (rd rs1 r : Reg) (imm : BitVec 12) (h : rd ≠ r) :
    (execInstrBr s (.SLTIU rd rs1 imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem getReg_exec_sltu_eq (s : State) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.SLTU rd rs1 rs2)).getReg rd =
      if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64 := by
  dsimp only [execInstrBr]
  have hv := gr_pc_eq (s := s) (rd := rd)
    (v := if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64) (p := s.pc + 4) h
  simpa [BitVec.ult] using hv
private theorem getReg_exec_sltiu_eq (s : State) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.SLTIU rd rs1 imm)).getReg rd =
      if BitVec.ult (s.getReg rs1) (signExtend12 imm) then 1#64 else 0#64 := by
  dsimp only [execInstrBr]
  have hv := gr_pc_eq (s := s) (rd := rd)
    (v := if BitVec.ult (s.getReg rs1) (signExtend12 imm) then 1#64 else 0#64) (p := s.pc + 4) h
  simpa [BitVec.ult] using hv
private theorem getReg_exec_xor_eq (s : State) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.XOR rd rs1 rs2)).getReg rd = s.getReg rs1 ^^^ s.getReg rs2 := gr_pc_eq h
private theorem getReg_exec_or_eq (s : State) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.OR rd rs1 rs2)).getReg rd = s.getReg rs1 ||| s.getReg rs2 := gr_pc_eq h
private theorem getReg_exec_add_eq (s : State) (rd rs1 rs2 : Reg) (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := gr_pc_eq h
private theorem getReg_exec_addi_eq (s : State) (rd rs1 : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg rd = s.getReg rs1 + signExtend12 imm := gr_pc_eq h

private theorem add256_regs_spec (b4 : State) :
    let c1 := execInstrBr b4 (.ADD .x5 .x5 .x10)
    let c2 := execInstrBr c1 (.SLTU .x29 .x5 .x10)
    let c3 := execInstrBr c2 (.ADD .x30 .x6 .x11)
    let c4 := execInstrBr c3 (.SLTU .x6 .x30 .x11)
    let c5 := execInstrBr c4 (.ADD .x30 .x30 .x29)
    let c6 := execInstrBr c5 (.SLTU .x29 .x30 .x29)
    let c7 := execInstrBr c6 (.OR .x29 .x6 .x29)
    let c8 := execInstrBr c7 (.ADDI .x6 .x30 0)
    let c9 := execInstrBr c8 (.ADD .x30 .x7 .x12)
    let c10 := execInstrBr c9 (.SLTU .x7 .x30 .x12)
    let c11 := execInstrBr c10 (.ADD .x30 .x30 .x29)
    let c12 := execInstrBr c11 (.SLTU .x29 .x30 .x29)
    let c13 := execInstrBr c12 (.OR .x29 .x7 .x29)
    let c14 := execInstrBr c13 (.ADDI .x7 .x30 0)
    let c15 := execInstrBr c14 (.ADD .x28 .x28 .x13)
    let c16 := execInstrBr c15 (.ADD .x28 .x28 .x29)
    c16.getReg .x5 = b4.getReg .x5 + b4.getReg .x10 ∧
    c16.getReg .x6 = b4.getReg .x6 + b4.getReg .x11 + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) ∧
    c16.getReg .x7 = b4.getReg .x7 + b4.getReg .x12 +
      ((if BitVec.ult (b4.getReg .x6 + b4.getReg .x11) (b4.getReg .x11) then 1#64 else 0#64) |||
       (if BitVec.ult (b4.getReg .x6 + b4.getReg .x11 + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64))
          (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) then 1#64 else 0#64)) ∧
    c16.getReg .x28 = b4.getReg .x28 + b4.getReg .x13 +
      ((if BitVec.ult (b4.getReg .x7 + b4.getReg .x12) (b4.getReg .x12) then 1#64 else 0#64) |||
       (if BitVec.ult (b4.getReg .x7 + b4.getReg .x12 +
          ((if BitVec.ult (b4.getReg .x6 + b4.getReg .x11) (b4.getReg .x11) then 1#64 else 0#64) |||
           (if BitVec.ult (b4.getReg .x6 + b4.getReg .x11 + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64))
              (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) then 1#64 else 0#64)))
          ((if BitVec.ult (b4.getReg .x6 + b4.getReg .x11) (b4.getReg .x11) then 1#64 else 0#64) |||
           (if BitVec.ult (b4.getReg .x6 + b4.getReg .x11 + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64))
              (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) then 1#64 else 0#64)) then 1#64 else 0#64)) := by
  intro c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
  have h1 : c1.getReg .x5 = b4.getReg .x5 + b4.getReg .x10 := getReg_exec_add_eq _ _ _ _ (by decide)
  have h2 : c2.getReg .x29 = if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h1, getReg_exec_add_ne _ _ _ _ _ (by decide)]
  have h3 : c3.getReg .x30 = b4.getReg .x6 + b4.getReg .x11 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide)]
  have h4 : c4.getReg .x6 = if BitVec.ult (b4.getReg .x6 + b4.getReg .x11) (b4.getReg .x11) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h3, getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide)]
  have h5 : c5.getReg .x30 = (b4.getReg .x6 + b4.getReg .x11) + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), h3, getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), h2]
  have h6 : c6.getReg .x29 = if BitVec.ult ((b4.getReg .x6 + b4.getReg .x11) + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64))
      (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h5, getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), h2]
  have h7 : c7.getReg .x29 = (if BitVec.ult (b4.getReg .x6 + b4.getReg .x11) (b4.getReg .x11) then 1#64 else 0#64) |||
      (if BitVec.ult ((b4.getReg .x6 + b4.getReg .x11) + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64))
        (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) then 1#64 else 0#64) := by
    rw [getReg_exec_or_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), h4, h6]
  have h8 : c8.getReg .x6 = (b4.getReg .x6 + b4.getReg .x11) + (if BitVec.ult (b4.getReg .x5 + b4.getReg .x10) (b4.getReg .x10) then 1#64 else 0#64) := by
    rw [getReg_exec_addi_eq _ _ _ _ (by decide), getReg_exec_or_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), h5]; simp [signExtend12]
  have hc8_keep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x29 → r ≠ .x30 → c8.getReg r = b4.getReg r := by
    intro r h5' h6' h29' h30'
    rw [getReg_exec_addi_ne _ _ _ _ _ h6'.symm, getReg_exec_or_ne _ _ _ _ _ h29'.symm,
      getReg_exec_sltu_ne _ _ _ _ _ h29'.symm, getReg_exec_add_ne _ _ _ _ _ h30'.symm,
      getReg_exec_sltu_ne _ _ _ _ _ h6'.symm, getReg_exec_add_ne _ _ _ _ _ h30'.symm,
      getReg_exec_sltu_ne _ _ _ _ _ h29'.symm, getReg_exec_add_ne _ _ _ _ _ h5'.symm]
  have h9 : c9.getReg .x30 = b4.getReg .x7 + b4.getReg .x12 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide),
      hc8_keep .x7 (by decide) (by decide) (by decide) (by decide),
      hc8_keep .x12 (by decide) (by decide) (by decide) (by decide)]
  have h10 : c10.getReg .x7 = if BitVec.ult (b4.getReg .x7 + b4.getReg .x12) (b4.getReg .x12) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h9, getReg_exec_add_ne _ _ _ _ _ (by decide),
      hc8_keep .x12 (by decide) (by decide) (by decide) (by decide)]
  have h11 : c11.getReg .x30 = (b4.getReg .x7 + b4.getReg .x12) + c7.getReg .x29 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), h9,
      getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide)]
  have h12 : c12.getReg .x29 = if BitVec.ult ((b4.getReg .x7 + b4.getReg .x12) + c7.getReg .x29) (c7.getReg .x29) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h11,
      getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide)]
  have h13 : c13.getReg .x29 = (if BitVec.ult (b4.getReg .x7 + b4.getReg .x12) (b4.getReg .x12) then 1#64 else 0#64) |||
      (if BitVec.ult ((b4.getReg .x7 + b4.getReg .x12) + c7.getReg .x29) (c7.getReg .x29) then 1#64 else 0#64) := by
    rw [getReg_exec_or_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), h10, h12]
  have h14 : c14.getReg .x7 = (b4.getReg .x7 + b4.getReg .x12) + c7.getReg .x29 := by
    rw [getReg_exec_addi_eq _ _ _ _ (by decide), getReg_exec_or_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), h11]; simp [signExtend12]
  have hc14_keep : ∀ r : Reg, r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → c14.getReg r = c8.getReg r := by
    intro r h7' h29' h30'
    rw [getReg_exec_addi_ne _ _ _ _ _ h7'.symm, getReg_exec_or_ne _ _ _ _ _ h29'.symm,
      getReg_exec_sltu_ne _ _ _ _ _ h29'.symm, getReg_exec_add_ne _ _ _ _ _ h30'.symm,
      getReg_exec_sltu_ne _ _ _ _ _ h7'.symm, getReg_exec_add_ne _ _ _ _ _ h30'.symm]
  have h15 : c15.getReg .x28 = b4.getReg .x28 + b4.getReg .x13 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide),
      hc14_keep .x28 (by decide) (by decide) (by decide), hc8_keep .x28 (by decide) (by decide) (by decide) (by decide),
      hc14_keep .x13 (by decide) (by decide) (by decide), hc8_keep .x13 (by decide) (by decide) (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      hc14_keep .x5 (by decide) (by decide) (by decide),
      getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_or_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide),
      getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      getReg_exec_sltu_ne _ _ _ _ _ (by decide), h1]
  · rw [getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      hc14_keep .x6 (by decide) (by decide) (by decide), h8]
  · rw [getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), h14, h7]
  · rw [getReg_exec_add_eq _ _ _ _ (by decide), h15, getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide), h13, h7]

private theorem neg256_regs_spec (e1 : State) :
    let n1 := execInstrBr e1 (.ADDI .x5 .x0 4095)
    let n2 := execInstrBr n1 (.XOR .x10 .x10 .x5)
    let n3 := execInstrBr n2 (.XOR .x11 .x11 .x5)
    let n4 := execInstrBr n3 (.XOR .x12 .x12 .x5)
    let n5 := execInstrBr n4 (.XOR .x13 .x13 .x5)
    let n6 := execInstrBr n5 (.ADDI .x10 .x10 1)
    let n7 := execInstrBr n6 (.SLTIU .x6 .x10 1)
    let n8 := execInstrBr n7 (.ADD .x11 .x11 .x6)
    let n9 := execInstrBr n8 (.SLTU .x6 .x11 .x6)
    let n10 := execInstrBr n9 (.ADD .x12 .x12 .x6)
    let n11 := execInstrBr n10 (.SLTU .x6 .x12 .x6)
    let n12 := execInstrBr n11 (.ADD .x13 .x13 .x6)
    n12.getReg .x10 = (e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64 ∧
    n12.getReg .x11 = (e1.getReg .x11 ^^^ BitVec.allOnes 64) + (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64) ∧
    n12.getReg .x12 = (e1.getReg .x12 ^^^ BitVec.allOnes 64) +
      (if BitVec.ult ((e1.getReg .x11 ^^^ BitVec.allOnes 64) + (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64))
        (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64) then 1#64 else 0#64) ∧
    n12.getReg .x13 = (e1.getReg .x13 ^^^ BitVec.allOnes 64) +
      (if BitVec.ult ((e1.getReg .x12 ^^^ BitVec.allOnes 64) +
        (if BitVec.ult ((e1.getReg .x11 ^^^ BitVec.allOnes 64) + (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64))
          (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64) then 1#64 else 0#64))
        (if BitVec.ult ((e1.getReg .x11 ^^^ BitVec.allOnes 64) + (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64))
          (if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64) then 1#64 else 0#64) then 1#64 else 0#64) := by
  intro n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12
  have hm1 : signExtend12 (4095 : BitVec 12) = BitVec.allOnes 64 := by decide
  have h1 : n1.getReg .x5 = BitVec.allOnes 64 := by
    rw [getReg_exec_addi_eq _ _ _ _ (by decide), getReg_x0, hm1]; simp
  have h2 : n2.getReg .x10 = e1.getReg .x10 ^^^ BitVec.allOnes 64 := by
    rw [getReg_exec_xor_eq _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide), h1]
  have h3 : n3.getReg .x11 = e1.getReg .x11 ^^^ BitVec.allOnes 64 := by
    rw [getReg_exec_xor_eq _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide),
      getReg_exec_xor_ne _ _ _ _ _ (by decide), h1]
  have h4 : n4.getReg .x12 = e1.getReg .x12 ^^^ BitVec.allOnes 64 := by
    rw [getReg_exec_xor_eq _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide),
      getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), h1]
  have h5 : n5.getReg .x13 = e1.getReg .x13 ^^^ BitVec.allOnes 64 := by
    rw [getReg_exec_xor_eq _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide),
      getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), h1]
  have h6 : n6.getReg .x10 = (e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64 := by
    rw [getReg_exec_addi_eq _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), h2, bv64_sext_1]
  have h7 : n7.getReg .x6 = if BitVec.ult ((e1.getReg .x10 ^^^ BitVec.allOnes 64) + 1#64) 1#64 then 1#64 else 0#64 := by
    rw [getReg_exec_sltiu_eq _ _ _ _ (by decide), h6, bv64_sext_1]
  have h8 : n8.getReg .x11 = (e1.getReg .x11 ^^^ BitVec.allOnes 64) + n7.getReg .x6 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide), getReg_exec_sltiu_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide),
      getReg_exec_xor_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), h3]
  have h9 : n9.getReg .x6 = if BitVec.ult ((e1.getReg .x11 ^^^ BitVec.allOnes 64) + n7.getReg .x6) (n7.getReg .x6) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h8, getReg_exec_add_ne _ _ _ _ _ (by decide)]
  have h10 : n10.getReg .x12 = (e1.getReg .x12 ^^^ BitVec.allOnes 64) + n9.getReg .x6 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      getReg_exec_sltiu_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_xor_ne _ _ _ _ _ (by decide), h4]
  have h11 : n11.getReg .x6 = if BitVec.ult ((e1.getReg .x12 ^^^ BitVec.allOnes 64) + n9.getReg .x6) (n9.getReg .x6) then 1#64 else 0#64 := by
    rw [getReg_exec_sltu_eq _ _ _ _ (by decide), h10, getReg_exec_add_ne _ _ _ _ _ (by decide)]
  have h12 : n12.getReg .x13 = (e1.getReg .x13 ^^^ BitVec.allOnes 64) + n11.getReg .x6 := by
    rw [getReg_exec_add_eq _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltiu_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide), h5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltiu_ne _ _ _ _ _ (by decide), h6]
  · rw [getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
      getReg_exec_sltu_ne _ _ _ _ _ (by decide), h8, h7]
  · rw [getReg_exec_add_ne _ _ _ _ _ (by decide), getReg_exec_sltu_ne _ _ _ _ _ (by decide), h10, h9, h7]
  · rw [h12, h11, h9, h7]

private theorem add256_regs_keep (b4 : State) (r : Reg)
    (h5 : r ≠ .x5) (h6 : r ≠ .x6) (h7 : r ≠ .x7) (h28 : r ≠ .x28) (h29 : r ≠ .x29) (h30 : r ≠ .x30) :
    let c1 := execInstrBr b4 (.ADD .x5 .x5 .x10)
    let c2 := execInstrBr c1 (.SLTU .x29 .x5 .x10)
    let c3 := execInstrBr c2 (.ADD .x30 .x6 .x11)
    let c4 := execInstrBr c3 (.SLTU .x6 .x30 .x11)
    let c5 := execInstrBr c4 (.ADD .x30 .x30 .x29)
    let c6 := execInstrBr c5 (.SLTU .x29 .x30 .x29)
    let c7 := execInstrBr c6 (.OR .x29 .x6 .x29)
    let c8 := execInstrBr c7 (.ADDI .x6 .x30 0)
    let c9 := execInstrBr c8 (.ADD .x30 .x7 .x12)
    let c10 := execInstrBr c9 (.SLTU .x7 .x30 .x12)
    let c11 := execInstrBr c10 (.ADD .x30 .x30 .x29)
    let c12 := execInstrBr c11 (.SLTU .x29 .x30 .x29)
    let c13 := execInstrBr c12 (.OR .x29 .x7 .x29)
    let c14 := execInstrBr c13 (.ADDI .x7 .x30 0)
    let c15 := execInstrBr c14 (.ADD .x28 .x28 .x13)
    let c16 := execInstrBr c15 (.ADD .x28 .x28 .x29)
    c16.getReg r = b4.getReg r := by
  intro c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16
  rw [getReg_exec_add_ne _ _ _ _ _ h28.symm, getReg_exec_add_ne _ _ _ _ _ h28.symm,
    getReg_exec_addi_ne _ _ _ _ _ h7.symm, getReg_exec_or_ne _ _ _ _ _ h29.symm,
    getReg_exec_sltu_ne _ _ _ _ _ h29.symm, getReg_exec_add_ne _ _ _ _ _ h30.symm,
    getReg_exec_sltu_ne _ _ _ _ _ h7.symm, getReg_exec_add_ne _ _ _ _ _ h30.symm,
    getReg_exec_addi_ne _ _ _ _ _ h6.symm, getReg_exec_or_ne _ _ _ _ _ h29.symm,
    getReg_exec_sltu_ne _ _ _ _ _ h29.symm, getReg_exec_add_ne _ _ _ _ _ h30.symm,
    getReg_exec_sltu_ne _ _ _ _ _ h6.symm, getReg_exec_add_ne _ _ _ _ _ h30.symm,
    getReg_exec_sltu_ne _ _ _ _ _ h29.symm, getReg_exec_add_ne _ _ _ _ _ h5.symm]

private theorem neg256_regs_keep (e1 : State) (r : Reg)
    (h5 : r ≠ .x5) (h6 : r ≠ .x6) (h10 : r ≠ .x10) (h11 : r ≠ .x11) (h12 : r ≠ .x12) (h13 : r ≠ .x13) :
    let n1 := execInstrBr e1 (.ADDI .x5 .x0 4095)
    let n2 := execInstrBr n1 (.XOR .x10 .x10 .x5)
    let n3 := execInstrBr n2 (.XOR .x11 .x11 .x5)
    let n4 := execInstrBr n3 (.XOR .x12 .x12 .x5)
    let n5 := execInstrBr n4 (.XOR .x13 .x13 .x5)
    let n6 := execInstrBr n5 (.ADDI .x10 .x10 1)
    let n7 := execInstrBr n6 (.SLTIU .x6 .x10 1)
    let n8 := execInstrBr n7 (.ADD .x11 .x11 .x6)
    let n9 := execInstrBr n8 (.SLTU .x6 .x11 .x6)
    let n10 := execInstrBr n9 (.ADD .x12 .x12 .x6)
    let n11 := execInstrBr n10 (.SLTU .x6 .x12 .x6)
    let n12 := execInstrBr n11 (.ADD .x13 .x13 .x6)
    n12.getReg r = e1.getReg r := by
  intro n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12
  rw [getReg_exec_add_ne _ _ _ _ _ h13.symm, getReg_exec_sltu_ne _ _ _ _ _ h6.symm,
    getReg_exec_add_ne _ _ _ _ _ h12.symm, getReg_exec_sltu_ne _ _ _ _ _ h6.symm,
    getReg_exec_add_ne _ _ _ _ _ h11.symm, getReg_exec_sltiu_ne _ _ _ _ _ h6.symm,
    getReg_exec_addi_ne _ _ _ _ _ h10.symm, getReg_exec_xor_ne _ _ _ _ _ h13.symm,
    getReg_exec_xor_ne _ _ _ _ _ h12.symm, getReg_exec_xor_ne _ _ _ _ _ h11.symm,
    getReg_exec_xor_ne _ _ _ _ _ h10.symm, getReg_exec_addi_ne _ _ _ _ _ h5.symm]

private theorem ec_done_neg {regions : MemoryRegions} {num : Int} (e1 : State)
    (pe1 : e1.pc = BitVec.ofNat 64 (4096 + 4 * 431))
    (he1_val : toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) = num)
    (hnum_bd : |num| ≤ 3 * (5 * 2 ^ 107 : Int)) :
    ∃ n12, GuardedRuns regions image e1 n12 12 12 ∧
      n12.pc = BitVec.ofNat 64 (4096 + 4 * 443) ∧
      n12.mem = e1.mem ∧
      toI256 (n12.getReg .x10) (n12.getReg .x11) (n12.getReg .x12) (n12.getReg .x13) = -num ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        n12.getReg r = e1.getReg r) := by
  let n1 := execInstrBr e1 (.ADDI .x5 .x0 4095)
  let n2 := execInstrBr n1 (.XOR .x10 .x10 .x5)
  let n3 := execInstrBr n2 (.XOR .x11 .x11 .x5)
  let n4 := execInstrBr n3 (.XOR .x12 .x12 .x5)
  let n5 := execInstrBr n4 (.XOR .x13 .x13 .x5)
  let n6 := execInstrBr n5 (.ADDI .x10 .x10 1)
  let n7 := execInstrBr n6 (.SLTIU .x6 .x10 1)
  let n8 := execInstrBr n7 (.ADD .x11 .x11 .x6)
  let n9 := execInstrBr n8 (.SLTU .x6 .x11 .x6)
  let n10 := execInstrBr n9 (.ADD .x12 .x12 .x6)
  let n11 := execInstrBr n10 (.SLTU .x6 .x12 .x6)
  let n12 := execInstrBr n11 (.ADD .x13 .x13 .x6)
  have pn1 : n1.pc = BitVec.ofNat 64 (4096 + 4 * 432) := (pc_exec_addi ..).trans (b_pc_adv e1 431 pe1)
  have pn2 : n2.pc = BitVec.ofNat 64 (4096 + 4 * 433) := (pc_exec_xor ..).trans (b_pc_adv n1 432 pn1)
  have pn3 : n3.pc = BitVec.ofNat 64 (4096 + 4 * 434) := (pc_exec_xor ..).trans (b_pc_adv n2 433 pn2)
  have pn4 : n4.pc = BitVec.ofNat 64 (4096 + 4 * 435) := (pc_exec_xor ..).trans (b_pc_adv n3 434 pn3)
  have pn5 : n5.pc = BitVec.ofNat 64 (4096 + 4 * 436) := (pc_exec_xor ..).trans (b_pc_adv n4 435 pn4)
  have pn6 : n6.pc = BitVec.ofNat 64 (4096 + 4 * 437) := (pc_exec_addi ..).trans (b_pc_adv n5 436 pn5)
  have pn7 : n7.pc = BitVec.ofNat 64 (4096 + 4 * 438) := (pc_exec_sltiu ..).trans (b_pc_adv n6 437 pn6)
  have pn8 : n8.pc = BitVec.ofNat 64 (4096 + 4 * 439) := (pc_exec_add ..).trans (b_pc_adv n7 438 pn7)
  have pn9 : n9.pc = BitVec.ofNat 64 (4096 + 4 * 440) := (pc_exec_sltu ..).trans (b_pc_adv n8 439 pn8)
  have pn10 : n10.pc = BitVec.ofNat 64 (4096 + 4 * 441) := (pc_exec_add ..).trans (b_pc_adv n9 440 pn9)
  have pn11 : n11.pc = BitVec.ofNat 64 (4096 + 4 * 442) := (pc_exec_sltu ..).trans (b_pc_adv n10 441 pn10)
  have pn12 : n12.pc = BitVec.ofNat 64 (4096 + 4 * 443) := (pc_exec_add ..).trans (b_pc_adv n11 442 pn11)
  have r_neg : GuardedRuns regions image e1 n12 12 12 := by
    have := (((((((((((b_pure (regions := regions) e1 431 _ (by decide) pe1 dec_431).thenDo
      (b_pure (regions := regions) n1 432 _ (by decide) pn1 dec_432)).thenDo
      (b_pure (regions := regions) n2 433 _ (by decide) pn2 dec_433)).thenDo
      (b_pure (regions := regions) n3 434 _ (by decide) pn3 dec_434)).thenDo
      (b_pure (regions := regions) n4 435 _ (by decide) pn4 dec_435)).thenDo
      (b_pure (regions := regions) n5 436 _ (by decide) pn5 dec_436)).thenDo
      (b_pure (regions := regions) n6 437 _ (by decide) pn6 dec_437)).thenDo
      (b_pure (regions := regions) n7 438 _ (by decide) pn7 dec_438)).thenDo
      (b_pure (regions := regions) n8 439 _ (by decide) pn8 dec_439)).thenDo
      (b_pure (regions := regions) n9 440 _ (by decide) pn9 dec_440)).thenDo
      (b_pure (regions := regions) n10 441 _ (by decide) pn10 dec_441)).thenDo
      (b_pure (regions := regions) n11 442 _ (by decide) pn11 dec_442)
    simpa only [instructionCycles, Nat.reduceAdd] using this
  have hmem : n12.mem = e1.mem := by
    rw [mem_exec_add, mem_exec_sltu, mem_exec_add, mem_exec_sltu, mem_exec_add, mem_exec_sltiu,
      mem_exec_addi, mem_exec_xor, mem_exec_xor, mem_exec_xor, mem_exec_xor, mem_exec_addi]
  have hneg_val : toI256 (n12.getReg .x10) (n12.getReg .x11) (n12.getReg .x12) (n12.getReg .x13) = -num := by
    have hspec := neg256_spec (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13)
    dsimp only at hspec
    have hn12_eq := neg256_regs_spec e1
    dsimp only at hn12_eq
    rw [hn12_eq.1, hn12_eq.2.1, hn12_eq.2.2.1, hn12_eq.2.2.2]
    have hneg_u := hspec
    rw [← he1_val]
    have hhalf : (HALF256 : Int) = 2 ^ 255 := by decide
    have hnb := abs_le.mp (he1_val.symm ▸ hnum_bd)
    have hlo : -(HALF256 : Int) ≤ -toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) := by
      rw [hhalf]; linarith [hnb.2, show (3 * (5 * 2 ^ 107) : Int) ≤ 2 ^ 255 by norm_num]
    have hhi : -toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) < (HALF256 : Int) := by
      rw [hhalf]; linarith [hnb.1, show (3 * (5 * 2 ^ 107) : Int) < 2 ^ 255 by norm_num]
    rw [show BitVec.allOnes 64 = BitVec.ofInt 64 (-1) by decide]
    set x0 := e1.getReg .x10 ^^^ BitVec.ofInt 64 (-1)
    set x1 := e1.getReg .x11 ^^^ BitVec.ofInt 64 (-1)
    set x2 := e1.getReg .x12 ^^^ BitVec.ofInt 64 (-1)
    set x3 := e1.getReg .x13 ^^^ BitVec.ofInt 64 (-1)
    set r0 := x0 + 1#64; set c0 : Limb := if BitVec.ult r0 1#64 then 1#64 else 0#64
    set r1 := x1 + c0; set c1 : Limb := if BitVec.ult r1 c0 then 1#64 else 0#64
    set r2 := x2 + c1; set c2 : Limb := if BitVec.ult r2 c1 then 1#64 else 0#64
    set r3 := x3 + c2
    exact toI256_eq_of_mod_eq hlo hhi (by
      change (toU256 r0 r1 r2 r3 : Int) % (B256 : Int) = (-toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13)) % (B256 : Int)
      have hm := toI256_mod_eq (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13)
      have hult := toU256_lt (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13)
      have hcomp : toU256 r0 r1 r2 r3 = (B256 - toU256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13)) % B256 := hneg_u
      rw [hcomp, Int.natCast_emod, Int.emod_emod, Int.ofNat_sub (Nat.le_of_lt hult),
        Int.sub_emod, Int.emod_self, hm]
      have h0 : (0 : Int) = 0 % (B256 : Int) := (Int.zero_emod _).symm
      calc (0 - toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) % ↑B256) % ↑B256
          = (0 % ↑B256 - toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) % ↑B256) % ↑B256 := by rw [← h0]
        _ = (0 - toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13)) % ↑B256 := (Int.sub_emod ..).symm
        _ = -toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) % ↑B256 := by rw [zero_sub])
  exact ⟨n12, r_neg, pn12, hmem, hneg_val, fun r h5 h6 h10 h11 h12 h13 => neg256_regs_keep e1 r h5 h6 h10 h11 h12 h13⟩

private theorem ec_done_ldD {regions : MemoryRegions} {p k sb j : Nat}
    {G : Matrix (Fin k) (Fin k) Int} (n12 : State) (hj : j < k) (hk : k ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (pn12 : n12.pc = BitVec.ofNat 64 (4096 + 4 * 443))
    (hn12_19 : n12.getReg .x19 = BitVec.ofNat 64 j)
    (hn12_27 : n12.getReg .x27 = BitVec.ofNat 64 sb)
    (hD : HasD n12 sb k G) :
    ∃ f7, GuardedRuns regions image n12 f7 7 7 ∧
      f7.pc = BitVec.ofNat 64 (4096 + 4 * 450) ∧
      f7.mem = n12.mem ∧
      toI256 (f7.getReg .x14) (f7.getReg .x15) (f7.getReg .x16) (f7.getReg .x17) = bD G (j + 1) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → f7.getReg r = n12.getReg r) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  let f1 := execInstrBr n12 (.ADDI .x5 .x19 1)
  let f2 := execInstrBr f1 (.SLLI .x5 .x5 5)
  let f3 := execInstrBr f2 (.ADD .x5 .x27 .x5)
  let f4 := execInstrBr f3 (.LD .x14 .x5 128)
  let f5 := execInstrBr f4 (.LD .x15 .x5 136)
  let f6 := execInstrBr f5 (.LD .x16 .x5 144)
  let f7 := execInstrBr f6 (.LD .x17 .x5 152)
  have pf1 : f1.pc = BitVec.ofNat 64 (4096 + 4 * 444) := (pc_exec_addi ..).trans (b_pc_adv n12 443 pn12)
  have pf2 : f2.pc = BitVec.ofNat 64 (4096 + 4 * 445) := (pc_exec_slli ..).trans (b_pc_adv f1 444 pf1)
  have pf3 : f3.pc = BitVec.ofNat 64 (4096 + 4 * 446) := (pc_exec_add ..).trans (b_pc_adv f2 445 pf2)
  have pf4 : f4.pc = BitVec.ofNat 64 (4096 + 4 * 447) := (pc_exec_ld ..).trans (b_pc_adv f3 446 pf3)
  have pf5 : f5.pc = BitVec.ofNat 64 (4096 + 4 * 448) := (pc_exec_ld ..).trans (b_pc_adv f4 447 pf4)
  have pf6 : f6.pc = BitVec.ofNat 64 (4096 + 4 * 449) := (pc_exec_ld ..).trans (b_pc_adv f5 448 pf5)
  have pf7 : f7.pc = BitVec.ofNat 64 (4096 + 4 * 450) := (pc_exec_ld ..).trans (b_pc_adv f6 449 pf6)
  have hf3_5 : f3.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := by
    have hv1 : f1.getReg .x5 = n12.getReg .x19 + signExtend12 1 := gr_pc_eq (by decide)
    have hv2 : f2.getReg .x5 = f1.getReg .x5 <<< (5#6).toNat := gr_pc_eq (by decide)
    have hv3 : f3.getReg .x5 = f2.getReg .x27 + f2.getReg .x5 := gr_pc_eq (by decide)
    have hf2_27 : f2.getReg .x27 = BitVec.ofNat 64 sb := by
      rw [getReg_exec_slli_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide), hn12_27]
    rw [hv3, hv2, hv1, hf2_27, hn12_19, bv64_sext_1,
      show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) from (BitVec.ofNat_add j 1).symm,
      show (5#6).toNat = 5 by decide, bv64_slli_lt (j + 1) 5 (by decide) (by omega), bv64_add_nat]
    congr 1; omega
  have hf128 : f3.getReg .x5 + signExtend12 128 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 128) := by
    rw [hf3_5]; exact bv64_add_off (sb + 32 * (j + 1)) 128 (by omega) (by decide)
  have hf4_5 : f4.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hf3_5
  have hf5_5 : f5.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hf4_5
  have hf6_5 : f6.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hf5_5
  have hf136 : f4.getReg .x5 + signExtend12 136 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 136) := by
    rw [hf4_5]; exact bv64_add_off (sb + 32 * (j + 1)) 136 (by omega) (by decide)
  have hf144 : f5.getReg .x5 + signExtend12 144 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 144) := by
    rw [hf5_5]; exact bv64_add_off (sb + 32 * (j + 1)) 144 (by omega) (by decide)
  have hf152 : f6.getReg .x5 + signExtend12 152 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 152) := by
    rw [hf6_5]; exact bv64_add_off (sb + 32 * (j + 1)) 152 (by omega) (by decide)
  have r_ldD : GuardedRuns regions image n12 f7 7 7 := by
    have r443 := b_pure (regions := regions) n12 443 _ (by decide) pn12 dec_443
    have r444 := b_pure (regions := regions) f1 444 _ (by decide) pf1 dec_444
    have r445 := b_pure (regions := regions) f2 445 _ (by decide) pf2 dec_445
    have r446 := GuardedRuns.step_ld (regions := regions) (by decide) pf3 dec_446
      hf128 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 128 = scratchBase p k + (128 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))
    have r447 := GuardedRuns.step_ld (regions := regions) (by decide) pf4 dec_447
      hf136 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 136 = scratchBase p k + (136 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))
    have r448 := GuardedRuns.step_ld (regions := regions) (by decide) pf5 dec_448
      hf144 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 144 = scratchBase p k + (144 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))
    have r449 := GuardedRuns.step_ld (regions := regions) (by decide) pf6 dec_449
      hf152 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 152 = scratchBase p k + (152 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))
    simpa only [instructionCycles, Nat.reduceAdd] using (((((r443.thenDo r444).thenDo r445).thenDo r446).thenDo r447).thenDo r448).thenDo r449
  have hf3_mem : f3.mem = n12.mem := by rw [mem_exec_add, mem_exec_slli, mem_exec_addi]
  have hf7_mem : f7.mem = n12.mem := by rw [mem_exec_ld, mem_exec_ld, mem_exec_ld, mem_exec_ld, hf3_mem]
  have hf7_D : toI256 (f7.getReg .x14) (f7.getReg .x15) (f7.getReg .x16) (f7.getReg .x17) = bD G (j + 1) := by
    have hbase_d : sb + 32 * (j + 1) + 128 = dAddr sb (j + 1) 0 := by unfold dAddr; omega
    have h14 : f7.getReg .x14 = rdW n12 (dAddr sb (j + 1) 0) := by
      rw [getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
        getReg_exec_ld_ne _ _ _ _ _ (by decide), b_ld_val f3 .x14 .x5 128 _ hf128 (by decide),
        rdW_of_mem_eq hf3_mem, hbase_d]
    have h15 : f7.getReg .x15 = rdW n12 (dAddr sb (j + 1) 0 + 8) := by
      rw [getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
        b_ld_val f4 .x15 .x5 136 _ hf136 (by decide), rdW_of_mem_eq ((mem_exec_ld ..).trans hf3_mem)]
      congr 1; unfold dAddr; omega
    have h16 : f7.getReg .x16 = rdW n12 (dAddr sb (j + 1) 0 + 16) := by
      rw [getReg_exec_ld_ne _ _ _ _ _ (by decide),
        b_ld_val f5 .x16 .x5 144 _ hf144 (by decide), rdW_of_mem_eq ((mem_exec_ld ..).trans ((mem_exec_ld ..).trans hf3_mem))]
      congr 1; unfold dAddr; omega
    have h17 : f7.getReg .x17 = rdW n12 (dAddr sb (j + 1) 0 + 24) := by
      rw [b_ld_val f6 .x17 .x5 152 _ hf152 (by decide),
        rdW_of_mem_eq ((mem_exec_ld ..).trans ((mem_exec_ld ..).trans ((mem_exec_ld ..).trans hf3_mem)))]
      congr 1; unfold dAddr; omega
    rw [h14, h15, h16, h17]
    simpa [readI256, dAddr, Nat.add_assoc] using hD (j + 1) (by omega)
  have hf7_keep : ∀ r : Reg, r ≠ .x5 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → f7.getReg r = n12.getReg r := by
    intro r h5 h14 h15 h16 h17
    rw [getReg_exec_ld_ne _ _ _ _ _ h17.symm, getReg_exec_ld_ne _ _ _ _ _ h16.symm,
      getReg_exec_ld_ne _ _ _ _ _ h15.symm, getReg_exec_ld_ne _ _ _ _ _ h14.symm,
      getReg_exec_add_ne _ _ _ _ _ h5.symm, getReg_exec_slli_ne _ _ _ _ _ h5.symm,
      getReg_exec_addi_ne _ _ _ _ _ h5.symm]
  exact ⟨f7, r_ldD, pf7, hf7_mem, hf7_D, hf7_keep⟩

private theorem ec_loop_add_store {regions : MemoryRegions} {p k sb t : Nat}
    {acc prod : Int} (a16 : State) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (pa16' : a16.pc = BitVec.ofNat 64 (4096 + 4 * 401))
    (ha16_27 : a16.getReg .x27 = BitVec.ofNat 64 sb)
    (hacc : readI256 a16 (t0Addr sb 0) = acc)
    (hprod : toI256 (a16.getReg .x10) (a16.getReg .x11) (a16.getReg .x12) (a16.getReg .x13) = prod)
    (hacc_bd : |acc| ≤ 3 * (5 * 2 ^ 107 : Int))
    (hprod_bd : |prod| ≤ 5 * 2 ^ 107) :
    ∃ d3, GuardedRuns regions image a16 d3 26 26 ∧
      d3.pc = BitVec.ofNat 64 (4096 + 4 * 383) ∧
      readI256 d3 (t0Addr sb 0) = acc + prod ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW d3 a = rdW a16 a) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x20 →
        d3.getReg r = a16.getReg r) ∧
      d3.getReg .x20 = a16.getReg .x20 + 1#64 := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  let b1 := execInstrBr a16 (.LD .x5 .x27 544)
  let b2 := execInstrBr b1 (.LD .x6 .x27 552)
  let b3 := execInstrBr b2 (.LD .x7 .x27 560)
  let b4 := execInstrBr b3 (.LD .x28 .x27 568)
  have pb1 : b1.pc = BitVec.ofNat 64 (4096 + 4 * 402) := (pc_exec_ld ..).trans (b_pc_adv a16 401 pa16')
  have pb2 : b2.pc = BitVec.ofNat 64 (4096 + 4 * 403) := (pc_exec_ld ..).trans (b_pc_adv b1 402 pb1)
  have pb3 : b3.pc = BitVec.ofNat 64 (4096 + 4 * 404) := (pc_exec_ld ..).trans (b_pc_adv b2 403 pb2)
  have pb4 : b4.pc = BitVec.ofNat 64 (4096 + 4 * 405) := (pc_exec_ld ..).trans (b_pc_adv b3 404 pb3)
  have hb544 : a16.getReg .x27 + signExtend12 544 = BitVec.ofNat 64 (sb + 544) := by rw [ha16_27]; exact bv64_add_off sb 544 (by omega) (by decide)
  have hb1_27 : b1.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans ha16_27
  have hb2_27 : b2.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hb1_27
  have hb3_27 : b3.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hb2_27
  have hb552 : b1.getReg .x27 + signExtend12 552 = BitVec.ofNat 64 (sb + 552) := by rw [hb1_27]; exact bv64_add_off sb 552 (by omega) (by decide)
  have hb560 : b2.getReg .x27 + signExtend12 560 = BitVec.ofNat 64 (sb + 560) := by rw [hb2_27]; exact bv64_add_off sb 560 (by omega) (by decide)
  have hb568 : b3.getReg .x27 + signExtend12 568 = BitVec.ofNat 64 (sb + 568) := by rw [hb3_27]; exact bv64_add_off sb 568 (by omega) (by decide)
  have r401 := GuardedRuns.step_ld (regions := regions) (by decide) pa16' dec_401
    hb544 (by unfold MEMORY_BYTES; omega) (by omega)
    (by rw [hsbb]; exact hperm.scr_r 544 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r402 := GuardedRuns.step_ld (regions := regions) (by decide) pb1 dec_402
    hb552 (by unfold MEMORY_BYTES; omega) (by omega)
    (by rw [hsbb]; exact hperm.scr_r 552 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r403 := GuardedRuns.step_ld (regions := regions) (by decide) pb2 dec_403
    hb560 (by unfold MEMORY_BYTES; omega) (by omega)
    (by rw [hsbb]; exact hperm.scr_r 560 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r404 := GuardedRuns.step_ld (regions := regions) (by decide) pb3 dec_404
    hb568 (by unfold MEMORY_BYTES; omega) (by omega)
    (by rw [hsbb]; exact hperm.scr_r 568 (by unfold SCRATCH_BYTES; omega) (by decide))
  have hld_t0 := ((r401.thenDo r402).thenDo r403).thenDo r404
  have hb4_t0 : b4.getReg .x5 = rdW a16 (sb + 544) ∧ b4.getReg .x6 = rdW a16 (sb + 552) ∧
      b4.getReg .x7 = rdW a16 (sb + 560) ∧ b4.getReg .x28 = rdW a16 (sb + 568) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
        getReg_exec_ld_ne _ _ _ _ _ (by decide), b_ld_val a16 .x5 .x27 544 _ hb544 (by decide)]
    · rw [getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
        b_ld_val b1 .x6 .x27 552 _ hb552 (by decide), rdW_of_mem_eq (mem_exec_ld ..)]
    · rw [getReg_exec_ld_ne _ _ _ _ _ (by decide),
        b_ld_val b2 .x7 .x27 560 _ hb560 (by decide), rdW_of_mem_eq ((mem_exec_ld ..).trans (mem_exec_ld ..))]
    · rw [b_ld_val b3 .x28 .x27 568 _ hb568 (by decide),
        rdW_of_mem_eq ((mem_exec_ld ..).trans ((mem_exec_ld ..).trans (mem_exec_ld ..)))]
  have hb4_keep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → b4.getReg r = a16.getReg r := by
    intro r h5 h6 h7 h28
    rw [getReg_exec_ld_ne _ _ _ _ _ h28.symm, getReg_exec_ld_ne _ _ _ _ _ h7.symm,
      getReg_exec_ld_ne _ _ _ _ _ h6.symm, getReg_exec_ld_ne _ _ _ _ _ h5.symm]
  let c1 := execInstrBr b4 (.ADD .x5 .x5 .x10)
  let c2 := execInstrBr c1 (.SLTU .x29 .x5 .x10)
  let c3 := execInstrBr c2 (.ADD .x30 .x6 .x11)
  let c4 := execInstrBr c3 (.SLTU .x6 .x30 .x11)
  let c5 := execInstrBr c4 (.ADD .x30 .x30 .x29)
  let c6 := execInstrBr c5 (.SLTU .x29 .x30 .x29)
  let c7 := execInstrBr c6 (.OR .x29 .x6 .x29)
  let c8 := execInstrBr c7 (.ADDI .x6 .x30 0)
  let c9 := execInstrBr c8 (.ADD .x30 .x7 .x12)
  let c10 := execInstrBr c9 (.SLTU .x7 .x30 .x12)
  let c11 := execInstrBr c10 (.ADD .x30 .x30 .x29)
  let c12 := execInstrBr c11 (.SLTU .x29 .x30 .x29)
  let c13 := execInstrBr c12 (.OR .x29 .x7 .x29)
  let c14 := execInstrBr c13 (.ADDI .x7 .x30 0)
  let c15 := execInstrBr c14 (.ADD .x28 .x28 .x13)
  let c16 := execInstrBr c15 (.ADD .x28 .x28 .x29)
  have pc1 : c1.pc = BitVec.ofNat 64 (4096 + 4 * 406) := (pc_exec_add ..).trans (b_pc_adv b4 405 pb4)
  have pc2 : c2.pc = BitVec.ofNat 64 (4096 + 4 * 407) := (pc_exec_sltu ..).trans (b_pc_adv c1 406 pc1)
  have pc3 : c3.pc = BitVec.ofNat 64 (4096 + 4 * 408) := (pc_exec_add ..).trans (b_pc_adv c2 407 pc2)
  have pc4 : c4.pc = BitVec.ofNat 64 (4096 + 4 * 409) := (pc_exec_sltu ..).trans (b_pc_adv c3 408 pc3)
  have pc5 : c5.pc = BitVec.ofNat 64 (4096 + 4 * 410) := (pc_exec_add ..).trans (b_pc_adv c4 409 pc4)
  have pc6 : c6.pc = BitVec.ofNat 64 (4096 + 4 * 411) := (pc_exec_sltu ..).trans (b_pc_adv c5 410 pc5)
  have pc7 : c7.pc = BitVec.ofNat 64 (4096 + 4 * 412) := (pc_exec_or ..).trans (b_pc_adv c6 411 pc6)
  have pc8 : c8.pc = BitVec.ofNat 64 (4096 + 4 * 413) := (pc_exec_addi ..).trans (b_pc_adv c7 412 pc7)
  have pc9 : c9.pc = BitVec.ofNat 64 (4096 + 4 * 414) := (pc_exec_add ..).trans (b_pc_adv c8 413 pc8)
  have pc10 : c10.pc = BitVec.ofNat 64 (4096 + 4 * 415) := (pc_exec_sltu ..).trans (b_pc_adv c9 414 pc9)
  have pc11 : c11.pc = BitVec.ofNat 64 (4096 + 4 * 416) := (pc_exec_add ..).trans (b_pc_adv c10 415 pc10)
  have pc12 : c12.pc = BitVec.ofNat 64 (4096 + 4 * 417) := (pc_exec_sltu ..).trans (b_pc_adv c11 416 pc11)
  have pc13 : c13.pc = BitVec.ofNat 64 (4096 + 4 * 418) := (pc_exec_or ..).trans (b_pc_adv c12 417 pc12)
  have pc14 : c14.pc = BitVec.ofNat 64 (4096 + 4 * 419) := (pc_exec_addi ..).trans (b_pc_adv c13 418 pc13)
  have pc15 : c15.pc = BitVec.ofNat 64 (4096 + 4 * 420) := (pc_exec_add ..).trans (b_pc_adv c14 419 pc14)
  have pc16 : c16.pc = BitVec.ofNat 64 (4096 + 4 * 421) := (pc_exec_add ..).trans (b_pc_adv c15 420 pc15)
  have r_add := (((((((((((((((b_pure (regions := regions) b4 405 _ (by decide) pb4 dec_405).thenDo
    (b_pure (regions := regions) c1 406 _ (by decide) pc1 dec_406)).thenDo
    (b_pure (regions := regions) c2 407 _ (by decide) pc2 dec_407)).thenDo
    (b_pure (regions := regions) c3 408 _ (by decide) pc3 dec_408)).thenDo
    (b_pure (regions := regions) c4 409 _ (by decide) pc4 dec_409)).thenDo
    (b_pure (regions := regions) c5 410 _ (by decide) pc5 dec_410)).thenDo
    (b_pure (regions := regions) c6 411 _ (by decide) pc6 dec_411)).thenDo
    (b_pure (regions := regions) c7 412 _ (by decide) pc7 dec_412)).thenDo
    (b_pure (regions := regions) c8 413 _ (by decide) pc8 dec_413)).thenDo
    (b_pure (regions := regions) c9 414 _ (by decide) pc9 dec_414)).thenDo
    (b_pure (regions := regions) c10 415 _ (by decide) pc10 dec_415)).thenDo
    (b_pure (regions := regions) c11 416 _ (by decide) pc11 dec_416)).thenDo
    (b_pure (regions := regions) c12 417 _ (by decide) pc12 dec_417)).thenDo
    (b_pure (regions := regions) c13 418 _ (by decide) pc13 dec_418)).thenDo
    (b_pure (regions := regions) c14 419 _ (by decide) pc14 dec_419)).thenDo
    (b_pure (regions := regions) c15 420 _ (by decide) pc15 dec_420)
  have hadd_i256 : toI256 (c16.getReg .x5) (c16.getReg .x6) (c16.getReg .x7) (c16.getReg .x28) = acc + prod := by
    have hmod := add256_mod_spec (b4.getReg .x5) (b4.getReg .x6) (b4.getReg .x7) (b4.getReg .x28)
      (b4.getReg .x10) (b4.getReg .x11) (b4.getReg .x12) (b4.getReg .x13)
    dsimp only at hmod
    have hc16_vals := add256_regs_spec b4
    dsimp only at hc16_vals
    rw [hc16_vals.1, hc16_vals.2.1, hc16_vals.2.2.1, hc16_vals.2.2.2]
    have hba : toI256 (b4.getReg .x5) (b4.getReg .x6) (b4.getReg .x7) (b4.getReg .x28) = acc := by
      rw [hb4_t0.1, hb4_t0.2.1, hb4_t0.2.2.1, hb4_t0.2.2.2]
      simpa [readI256, t0Addr, Nat.add_assoc] using hacc
    have hbb : toI256 (b4.getReg .x10) (b4.getReg .x11) (b4.getReg .x12) (b4.getReg .x13) = prod := by
      rw [hb4_keep .x10 (by decide) (by decide) (by decide) (by decide),
        hb4_keep .x11 (by decide) (by decide) (by decide) (by decide),
        hb4_keep .x12 (by decide) (by decide) (by decide) (by decide),
        hb4_keep .x13 (by decide) (by decide) (by decide) (by decide), hprod]
    have hb1 := abs_le.mp hacc_bd
    have hb2 := abs_le.mp hprod_bd
    have hhalf : (HALF256 : Int) = 2 ^ 255 := by decide
    have hlo : -(HALF256 : Int) ≤ acc + prod := by
      rw [hhalf]; exact le_trans (by norm_num : -(2 ^ 255 : Int) ≤ -3 * (5 * 2 ^ 107) - 5 * 2 ^ 107) (add_le_add hb1.1 hb2.1)
    have hhi : acc + prod < (HALF256 : Int) := by
      rw [hhalf]; exact lt_of_le_of_lt (add_le_add hb1.2 hb2.2) (by norm_num : 3 * (5 * 2 ^ 107 : Int) + 5 * 2 ^ 107 < 2 ^ 255)
    have hadd_eq := toI256_of_add_mod hmod (by rw [hba, hbb]; exact hlo) (by rw [hba, hbb]; exact hhi)
    rw [hadd_eq, hba, hbb]
  have hc16_27 : c16.getReg .x27 = BitVec.ofNat 64 (sb + 0) := by
    rw [Nat.add_zero, add256_regs_keep b4 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hb4_keep .x27 (by decide) (by decide) (by decide) (by decide), ha16_27]
  obtain ⟨d1, rsd, pd1, hd1_reg, hd1_mem⟩ :=
    run_sd256 hsb hperm (idx := 421) (rs1 := .x27) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
      (base := 544) (soff := 0) (by decide) pc16 hc16_27
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) (by decide)
      dec_421 dec_422 dec_423 dec_424
  let d2 := execInstrBr d1 (.ADDI .x20 .x20 1)
  let d3 := execInstrBr d2 (.JAL .x0 2096980)
  have pd2 : d2.pc = BitVec.ofNat 64 (4096 + 4 * 426) := (pc_exec_addi ..).trans (b_pc_adv d1 425 pd1)
  have rd2 := b_pure (regions := regions) d1 425 _ (by decide) pd1 dec_425
  have rd3 := b_pure (regions := regions) d2 426 _ (by decide) pd2 dec_426
  have pd3 : d3.pc = BitVec.ofNat 64 (4096 + 4 * 383) := by
    dsimp only [d3, execInstrBr, MachineState.setPC]; rw [pd2]; exact pc_jal_426_383
  have hd3_mem_d1 : d3.mem = d1.mem := (mem_exec_jal ..).trans (mem_exec_addi ..)
  have hc16_mem : c16.mem = a16.mem := by
    rw [mem_exec_add, mem_exec_add, mem_exec_addi, mem_exec_or, mem_exec_sltu, mem_exec_add, mem_exec_sltu,
      mem_exec_add, mem_exec_addi, mem_exec_or, mem_exec_sltu, mem_exec_add, mem_exec_sltu, mem_exec_add,
      mem_exec_sltu, mem_exec_add, mem_exec_ld, mem_exec_ld, mem_exec_ld, mem_exec_ld]
  have hd3_acc : readI256 d3 (t0Addr sb 0) = acc + prod := by
    have hmem_d3 : ∀ a, rdW d3 a = rdW d1 a := fun a => rdW_of_mem_eq hd3_mem_d1 a
    simp only [readI256, hmem_d3, t0Addr]
    have h0 := hd1_mem (sb + 544) (by omega)
    have h1 := hd1_mem (sb + 544 + 8) (by omega)
    have h2 := hd1_mem (sb + 544 + 16) (by omega)
    have h3 := hd1_mem (sb + 544 + 24) (by omega)
    simp only [Nat.add_zero, show sb + 0 + 544 = sb + 544 by omega,
      show sb + 0 + 544 + 8 = sb + 544 + 8 by omega,
      show sb + 0 + 544 + 16 = sb + 544 + 16 by omega,
      show sb + 0 + 544 + 24 = sb + 544 + 24 by omega] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]; simpa [Nat.add_assoc] using hadd_i256
  have hd3_mem : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW d3 a = rdW a16 a := by
    intro a ha ho
    rw [rdW_of_mem_eq hd3_mem_d1 a, hd1_mem a ha]
    split_ifs with e0 e1 e2 e3
    · omega
    · omega
    · omega
    · omega
    · exact rdW_of_mem_eq hc16_mem a
  have hd3_keep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x20 →
      d3.getReg r = a16.getReg r := by
    intro r h5 h6 h7 h28 h29 h30 h20
    rw [getReg_exec_jal_x0,
      getReg_exec_addi_ne _ _ _ _ _ h20.symm, hd1_reg r,
      add256_regs_keep b4 r h5 h6 h7 h28 h29 h30,
      hb4_keep r h5 h6 h7 h28]
  have hd3_20 : d3.getReg .x20 = a16.getReg .x20 + 1#64 := by
    rw [getReg_exec_jal_x0,
      getReg_exec_addi_eq _ _ _ _ (by decide), hd1_reg .x20,
      add256_regs_keep b4 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hb4_keep .x20 (by decide) (by decide) (by decide) (by decide), bv64_sext_1]
  have r_tot : GuardedRuns regions image a16 d3 26 26 := by
    have := (((hld_t0.thenDo r_add).thenDo rsd).thenDo rd2).thenDo rd3
    simpa only [instructionCycles, Nat.reduceAdd] using this
  exact ⟨d3, r_tot, pd3, hd3_acc, hd3_mem, hd3_keep, hd3_20⟩

private theorem ec_done_epi {regions : MemoryRegions} {p k sb : Nat} {res : Int}
    (s g0 : State) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (pg0' : g0.pc = BitVec.ofNat 64 (4096 + 4 * 451))
    (hg0_27 : g0.getReg .x27 = BitVec.ofNat 64 sb)
    (hg0_res : g0.getReg .x10 = BitVec.ofInt 64 res)
    (hsaved : ∀ off, off = 576 ∨ off = 608 ∨ off = 624 ∨ off = 632 →
      rdW g0 (sb + off) =
        if off = 608 then s.getReg .x1
        else if off = 624 then s.getReg .x19
        else if off = 632 then s.getReg .x20
        else s.getReg .x18)
    (hother : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x8 → r ≠ .x9 → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → g0.getReg r = s.getReg r) :
    ∃ g5, GuardedRuns regions image g0 g5 5 5 ∧
      g5.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      g5.getReg .x10 = BitVec.ofInt 64 res ∧
      g5.mem = g0.mem ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x8 → r ≠ .x9 → g5.getReg r = s.getReg r) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align
  have hsbb := hsb.sb_eq
  let g1 := execInstrBr g0 (.LD .x18 .x27 576)
  let g2 := execInstrBr g1 (.LD .x19 .x27 624)
  let g3 := execInstrBr g2 (.LD .x20 .x27 632)
  let g4 := execInstrBr g3 (.LD .x1 .x27 608)
  let g5 := execInstrBr g4 (.JALR .x0 .x1 0)
  have pg1 : g1.pc = BitVec.ofNat 64 (4096 + 4 * 452) := (pc_exec_ld ..).trans (b_pc_adv g0 451 pg0')
  have pg2 : g2.pc = BitVec.ofNat 64 (4096 + 4 * 453) := (pc_exec_ld ..).trans (b_pc_adv g1 452 pg1)
  have pg3 : g3.pc = BitVec.ofNat 64 (4096 + 4 * 454) := (pc_exec_ld ..).trans (b_pc_adv g2 453 pg2)
  have pg4 : g4.pc = BitVec.ofNat 64 (4096 + 4 * 455) := (pc_exec_ld ..).trans (b_pc_adv g3 454 pg3)
  have hg1_27 : g1.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hg0_27
  have hg2_27 : g2.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hg1_27
  have hg3_27 : g3.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_ld_ne _ _ _ _ _ (by decide)).trans hg2_27
  have hg576 : g0.getReg .x27 + signExtend12 576 = BitVec.ofNat 64 (sb + 576) := by rw [hg0_27]; exact bv64_add_off sb 576 (by omega) (by decide)
  have hg624 : g1.getReg .x27 + signExtend12 624 = BitVec.ofNat 64 (sb + 624) := by rw [hg1_27]; exact bv64_add_off sb 624 (by omega) (by decide)
  have hg632 : g2.getReg .x27 + signExtend12 632 = BitVec.ofNat 64 (sb + 632) := by rw [hg2_27]; exact bv64_add_off sb 632 (by omega) (by decide)
  have hg608 : g3.getReg .x27 + signExtend12 608 = BitVec.ofNat 64 (sb + 608) := by rw [hg3_27]; exact bv64_add_off sb 608 (by omega) (by decide)
  have r_epi : GuardedRuns regions image g0 g5 5 5 := by
    have r451 := GuardedRuns.step_ld (regions := regions) (by decide) pg0' dec_451
      hg576 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 576 (by unfold SCRATCH_BYTES; omega) (by decide))
    have r452 := GuardedRuns.step_ld (regions := regions) (by decide) pg1 dec_452
      hg624 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 624 (by unfold SCRATCH_BYTES; omega) (by decide))
    have r453 := GuardedRuns.step_ld (regions := regions) (by decide) pg2 dec_453
      hg632 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 632 (by unfold SCRATCH_BYTES; omega) (by decide))
    have r454 := GuardedRuns.step_ld (regions := regions) (by decide) pg3 dec_454
      hg608 (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 608 (by unfold SCRATCH_BYTES; omega) (by decide))
    have r455 := b_pure (regions := regions) g4 455 _ (by decide) pg4 dec_455
    simpa only [instructionCycles, Nat.reduceAdd] using (((r451.thenDo r452).thenDo r453).thenDo r454).thenDo r455
  have hg4_1 : g4.getReg .x1 = s.getReg .x1 := by
    rw [b_ld_val g3 .x1 .x27 608 _ hg608 (by decide),
      rdW_of_mem_eq ((mem_exec_ld ..).trans ((mem_exec_ld ..).trans (mem_exec_ld ..))),
      hsaved 608 (by decide)]
    rfl
  have hg5_pc : g5.pc = (s.getReg .x1) &&& ~~~(1#64) := by
    dsimp only [g5, execInstrBr, MachineState.setPC]; rw [hg4_1]; simp [signExtend12]
  have hg5_10 : g5.getReg .x10 = BitVec.ofInt 64 res := by
    rw [getReg_exec_jalr_x0, getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
      getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide), hg0_res]
  have hg5_m : g5.mem = g0.mem := by
    rw [mem_exec_jalr, mem_exec_ld, mem_exec_ld, mem_exec_ld, mem_exec_ld]
  have hg5_reg : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x8 → r ≠ .x9 → g5.getReg r = s.getReg r := by
    intro r h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h8 h9
    by_cases h1 : r = .x1
    · subst h1; rw [getReg_exec_jalr_x0, hg4_1]
    · by_cases h18 : r = .x18
      · subst h18
        rw [getReg_exec_jalr_x0, getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
          getReg_exec_ld_ne _ _ _ _ _ (by decide), b_ld_val g0 .x18 .x27 576 _ hg576 (by decide), hsaved 576 (by decide)]
        rfl
      · by_cases h19 : r = .x19
        · subst h19
          rw [getReg_exec_jalr_x0, getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
            b_ld_val g1 .x19 .x27 624 _ hg624 (by decide), rdW_of_mem_eq (mem_exec_ld ..), hsaved 624 (by decide)]
          rfl
        · by_cases h20 : r = .x20
          · subst h20
            rw [getReg_exec_jalr_x0, getReg_exec_ld_ne _ _ _ _ _ (by decide),
              b_ld_val g2 .x20 .x27 632 _ hg632 (by decide), rdW_of_mem_eq ((mem_exec_ld ..).trans (mem_exec_ld ..)),
              hsaved 632 (by decide)]
            rfl
          · rw [getReg_exec_jalr_x0, getReg_exec_ld_ne _ _ _ _ _ (Ne.symm h1), getReg_exec_ld_ne _ _ _ _ _ (Ne.symm h20),
              getReg_exec_ld_ne _ _ _ _ _ (Ne.symm h19), getReg_exec_ld_ne _ _ _ _ _ (Ne.symm h18)]
            exact hother r h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h8 h9 h1 h18 h19 h20
  exact ⟨g5, r_epi, hg5_pc, hg5_10, hg5_m, hg5_reg⟩

private theorem ec_prologue {regions : MemoryRegions} {p k sb j : Nat}
    (s : State) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 373))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb) :
    ∃ s7, GuardedRuns regions image s s7 10 10 ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * 383) ∧
      readI256 s7 (t0Addr sb 0) = 0 ∧
      (∀ a, a < 2 ^ 64 →
        rdW s7 a =
          if a = sb + 608 then s.getReg .x1
          else if a = sb + 624 then s.getReg .x19
          else if a = sb + 632 then s.getReg .x20
          else if a = sb + 576 then s.getReg .x18
          else if sb + 544 ≤ a ∧ a < sb + 576 ∧ (a - sb) % 8 = 0 then 0#64
          else rdW s a) ∧
      s7.getReg .x19 = BitVec.ofNat 64 j ∧
      s7.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧
      s7.getReg .x26 = BitVec.ofNat 64 k ∧
      s7.getReg .x27 = BitVec.ofNat 64 sb ∧
      (∀ r : Reg, r ≠ .x19 → r ≠ .x20 → s7.getReg r = s.getReg r) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align
  have hsbb := hsb.sb_eq
  let s1 := execInstrBr s (.SD .x27 .x1 608)
  let s2 := execInstrBr s1 (.SD .x27 .x19 624)
  let s3 := execInstrBr s2 (.SD .x27 .x20 632)
  let s4 := execInstrBr s3 (.SD .x27 .x18 576)
  let s5 := execInstrBr s4 (.ADDI .x19 .x10 0)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 374) := (pc_exec_sd ..).trans (b_pc_adv s 373 hpc)
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 375) := (pc_exec_sd ..).trans (b_pc_adv s1 374 p1)
  have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 376) := (pc_exec_sd ..).trans (b_pc_adv s2 375 p2)
  have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 377) := (pc_exec_sd ..).trans (b_pc_adv s3 376 p3)
  have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 378) := (pc_exec_addi ..).trans (b_pc_adv s4 377 p4)
  have ha373 : s.getReg .x27 + signExtend12 608 = BitVec.ofNat 64 (sb + 608) := by
    rw [hs11]; exact bv64_add_off sb 608 (by omega) (by decide)
  have ha374 : s1.getReg .x27 + signExtend12 624 = BitVec.ofNat 64 (sb + 624) := by
    rw [getReg_exec_sd, hs11]; exact bv64_add_off sb 624 (by omega) (by decide)
  have ha375 : s2.getReg .x27 + signExtend12 632 = BitVec.ofNat 64 (sb + 632) := by
    rw [getReg_exec_sd, getReg_exec_sd, hs11]; exact bv64_add_off sb 632 (by omega) (by decide)
  have ha376 : s3.getReg .x27 + signExtend12 576 = BitVec.ofNat 64 (sb + 576) := by
    rw [getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, hs11]; exact bv64_add_off sb 576 (by omega) (by decide)
  have r373 := GuardedRuns.step_sd (regions := regions) (by decide) hpc dec_373 ha373
    (by unfold MEMORY_BYTES; omega) (by omega) (by rw [hsbb]; exact hperm.scr_w 608 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r374 := GuardedRuns.step_sd (regions := regions) (by decide) p1 dec_374 ha374
    (by unfold MEMORY_BYTES; omega) (by omega) (by rw [hsbb]; exact hperm.scr_w 624 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r375 := GuardedRuns.step_sd (regions := regions) (by decide) p2 dec_375 ha375
    (by unfold MEMORY_BYTES; omega) (by omega) (by rw [hsbb]; exact hperm.scr_w 632 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r376 := GuardedRuns.step_sd (regions := regions) (by decide) p3 dec_376 ha376
    (by unfold MEMORY_BYTES; omega) (by omega) (by rw [hsbb]; exact hperm.scr_w 576 (by unfold SCRATCH_BYTES; omega) (by decide))
  have r377 := b_pure (regions := regions) s4 377 _ (by decide) p4 dec_377
  have hs5_11 : s5.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, hs11]
  obtain ⟨s6, r378_381, p6, hs6_reg, hs6_mem⟩ :=
    run_sd256 hsb hperm (idx := 378) (rs1 := .x27) (r0 := .x0) (r1 := .x0) (r2 := .x0) (r3 := .x0)
      (base := 544) (soff := 0) (by decide) p5 (by rw [Nat.add_zero]; exact hs5_11)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) (by decide)
      dec_378 dec_379 dec_380 dec_381
  let s7 := execInstrBr s6 (.ADDI .x20 .x19 1)
  have p7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 383) := (pc_exec_addi ..).trans (b_pc_adv s6 382 p6)
  have r382 := b_pure (regions := regions) s6 382 _ (by decide) p6 dec_382
  have hs7_t0 : readI256 s7 (t0Addr sb 0) = 0 := by
    have hm : ∀ a, rdW s7 a = rdW s6 a := fun a => rdW_exec_pure _ _ _ (mem_exec_addi ..)
    simp only [readI256, hm, t0Addr]
    have h0 := hs6_mem (sb + 544) (by omega)
    have h1 := hs6_mem (sb + 544 + 8) (by omega)
    have h2 := hs6_mem (sb + 544 + 16) (by omega)
    have h3 := hs6_mem (sb + 544 + 24) (by omega)
    simp only [Nat.add_zero] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]; simp [getReg_x0, toI256, toU256, HALF256]
  have hs7_mem : ∀ a, a < 2 ^ 64 →
      rdW s7 a =
        if a = sb + 608 then s.getReg .x1
        else if a = sb + 624 then s.getReg .x19
        else if a = sb + 632 then s.getReg .x20
        else if a = sb + 576 then s.getReg .x18
        else if sb + 544 ≤ a ∧ a < sb + 576 ∧ (a - sb) % 8 = 0 then 0#64
        else rdW s a := by
    intro a ha
    rw [rdW_exec_pure _ _ _ (mem_exec_addi ..), hs6_mem a ha]
    have h4 : ∀ b, b < 2 ^ 64 → rdW s5 b =
        if b = sb + 576 then s.getReg .x18
        else if b = sb + 632 then s.getReg .x20
        else if b = sb + 624 then s.getReg .x19
        else if b = sb + 608 then s.getReg .x1
        else rdW s b := by
      intro b hb
      rw [rdW_exec_pure s4 (.ADDI .x19 .x10 0) b (mem_exec_addi ..),
        rdW_exec_sd s3 .x27 .x18 576 (sb + 576) b ha376 (by omega) hb,
        rdW_exec_sd s2 .x27 .x20 632 (sb + 632) b ha375 (by omega) hb,
        rdW_exec_sd s1 .x27 .x19 624 (sb + 624) b ha374 (by omega) hb,
        rdW_exec_sd s .x27 .x1 608 (sb + 608) b ha373 (by omega) hb]
      have g1 : s3.getReg .x18 = s.getReg .x18 := by rw [getReg_exec_sd, getReg_exec_sd, getReg_exec_sd]
      have g2 : s2.getReg .x20 = s.getReg .x20 := by rw [getReg_exec_sd, getReg_exec_sd]
      have g3 : s1.getReg .x19 = s.getReg .x19 := getReg_exec_sd ..
      rw [g1, g2, g3]
    rw [h4 a ha]
    have hx0 : s5.getReg .x0 = 0#64 := getReg_x0 _
    rw [hx0]
    split_ifs <;> first | rfl | omega
  have hs7_19 : s7.getReg .x19 = BitVec.ofNat 64 j := by
    rw [getReg_exec_addi_ne _ _ _ _ _ (by decide), hs6_reg,
      show s5.getReg .x19 = s4.getReg .x10 + signExtend12 0 from gr_pc_eq (by decide),
      getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, ha0]
    simp [signExtend12]
  have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 (j + 1) := by
    rw [show s7.getReg .x20 = s6.getReg .x19 + signExtend12 1 from gr_pc_eq (by decide),
      hs6_reg,
      show s5.getReg .x19 = s4.getReg .x10 + signExtend12 0 from gr_pc_eq (by decide),
      getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, ha0]
    simp only [show signExtend12 (0 : BitVec 12) = 0#64 from by decide, BitVec.add_zero]
    change BitVec.ofNat 64 j + signExtend12 1 = BitVec.ofNat 64 (j + 1)
    rw [bv64_sext_1]; exact (BitVec.ofNat_add j 1).symm
  have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 k := by
    rw [getReg_exec_addi_ne _ _ _ _ _ (by decide), hs6_reg,
      getReg_exec_addi_ne _ _ _ _ _ (by decide),
      getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, hs10]
  have hs7_27 : s7.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [getReg_exec_addi_ne _ _ _ _ _ (by decide), hs6_reg, hs5_11]
  have hs7_keep : ∀ r : Reg, r ≠ .x19 → r ≠ .x20 → s7.getReg r = s.getReg r := by
    intro r h19 h20
    rw [getReg_exec_addi_ne _ _ _ _ _ h20.symm, hs6_reg,
      getReg_exec_addi_ne _ _ _ _ _ h19.symm,
      getReg_exec_sd, getReg_exec_sd, getReg_exec_sd, getReg_exec_sd]
  have r_pre : GuardedRuns regions image s s7 10 10 := by
    have := (((((r373.thenDo r374).thenDo r375).thenDo r376).thenDo r377).thenDo r378_381).thenDo r382
    simpa only [instructionCycles, Nat.reduceAdd] using this
  exact ⟨s7, r_pre, p7, hs7_t0, hs7_mem, hs7_19, hs7_20, hs7_26, hs7_27, hs7_keep⟩

/-- `enum_center` (`idx = 373..455`): returns `roundSym (-∑_{t=j+1}^{k-1} bLam G t j * x t) (bD G (j+1))`
in `a0` (as signed `i64`), preserving `s2..s11`, `ra`, `G`, `D`, `LAM`, `X`, `BESTX`, `SAVE[1..3]`, `B`, `out`. -/
theorem run_enum_center {regions : MemoryRegions} {p k sb j : Nat}
    {G : Matrix (Fin k) (Fin k) Int} {x : Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hj : j < k) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 373))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hD : HasD s sb k G) (hLam : HasLam s sb k G) (hX : HasX s sb k x)
    (hDpos : 0 < bD G (j + 1)) (hDbd : bD G (j + 1) ≤ 2 ^ 108)
    (hred : ∀ t, j < t → t < k → |2 * bLam G t j| ≤ bD G (j + 1))
    (hxbd : ∀ t : Fin k, j < t.val → |x t| ≤ 5) :
    let num := ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t.val), bLam G t.val j * x t
    let res := roundSym (-num) (bD G (j + 1))
    ∃ s', GuardedRunsLe regions image s s' 12500 12500 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      s'.getReg .x10 = BitVec.ofInt 64 res ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x8 → r ≠ .x9 → s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW s' a = rdW s a) := by
  intro num res
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align
  have hsbb := hsb.sb_eq
  -- Prologue: 373..382 (save ra, s3, s4, s2; s3 := j; T0 := 0; s4 := j + 1)
  obtain ⟨s7, r_pre, p7, hs7_t0, hs7_mem, hs7_19, hs7_20, hs7_26, hs7_27, hs7_keep⟩ :=
    ec_prologue (regions := regions) s hsb hperm hpc ha0 hs10 hs11
  have hs7_out : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 < a) →
      (a ≠ sb + 608 ∧ a ≠ sb + 624 ∧ a ≠ sb + 632 ∧ a ≠ sb + 576) → rdW s7 a = rdW s a := by
    intro a ha hor hne; rw [hs7_mem a ha]
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
    rw [ite_eq_right (by omega)]
  -- Loop induction on `rem = k - t`: `ec_loop` (`idx = 383..426`)
  have hterm_bd : ∀ t : Fin k, j < t.val → |bLam G t.val j * x t| ≤ 5 * 2 ^ 107 := by
    intro t ht
    have hr := hred t.val ht t.isLt
    have hl : |bLam G t.val j| ≤ 2 ^ 107 := by
      have : 2 * |bLam G t.val j| ≤ 2 ^ 108 := by
        calc 2 * |bLam G t.val j| = |2 * bLam G t.val j| := by rw [abs_mul]; norm_num
          _ ≤ bD G (j + 1) := hr
          _ ≤ 2 ^ 108 := hDbd
      omega
    calc |bLam G t.val j * x t| = |bLam G t.val j| * |x t| := abs_mul _ _
      _ ≤ 2 ^ 107 * 5 := mul_le_mul hl (hxbd t ht) (abs_nonneg _) (by positivity)
      _ = 5 * 2 ^ 107 := by ring
  let psum : Nat → Int := fun t =>
    ∑ u ∈ Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t), bLam G u.val j * x u
  have hpsum_bd : ∀ t ≤ k, |psum t| ≤ (t - (j + 1) : Nat) * (5 * 2 ^ 107) := by
    intro t ht
    calc |psum t| ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t),
            |bLam G u.val j * x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t), (5 * 2 ^ 107 : Int) :=
          Finset.sum_le_sum (fun u hu => hterm_bd u (Finset.mem_filter.mp hu).2.1)
      _ = ((Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t)).card : Int) * (5 * 2 ^ 107) := by
          simp
      _ ≤ ((t - (j + 1) : Nat) : Int) * (5 * 2 ^ 107) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t)).card ≤ t - (j + 1) := by
            have hinj : ∀ u ∈ Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t),
                u.val ∈ Finset.Ico (j + 1) t := by
              intro u hu; have := (Finset.mem_filter.mp hu).2; exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
            calc _ ≤ (Finset.Ico (j + 1) t).card :=
                  Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h => Fin.ext h)
              _ = t - (j + 1) := Nat.card_Ico _ _
          exact_mod_cast hcard
  have hloop : ∀ (rem : Nat) (t : Nat) (st : State),
      k - t = rem → j + 1 ≤ t → t ≤ k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 383) →
      st.getReg .x19 = BitVec.ofNat 64 j →
      st.getReg .x20 = BitVec.ofNat 64 t →
      st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      readI256 st (t0Addr sb 0) = psum t →
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW st a = rdW s7 a) →
      (∀ r : Reg, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x19 → r ≠ .x20 → st.getReg r = s7.getReg r) →
      ∃ st', GuardedRunsLe regions image st st' (rem * 96 + 1) (rem * 112 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 427) ∧
        st'.getReg .x19 = BitVec.ofNat 64 j ∧
        st'.getReg .x26 = BitVec.ofNat 64 k ∧
        st'.getReg .x27 = BitVec.ofNat 64 sb ∧
        readI256 st' (t0Addr sb 0) = psum k ∧
        (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW st' a = rdW s7 a) ∧
        (∀ r : Reg, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
          r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
          r ≠ .x19 → r ≠ .x20 → st'.getReg r = s7.getReg r) := by
    intro rem
    induction rem with
    | zero =>
      intro t st hrem htj htk hpc' h19 h20 h26 h27 hacc hm' hr'
      have ht_eq : t = k := by omega
      subst ht_eq
      have hbr := b_pure (regions := regions) st 383 _ (by decide) hpc' dec_383
      let st1 := execInstrBr st (.BGE .x20 .x26 176)
      have hge : ¬(st.getReg .x20).slt (st.getReg .x26) := by
        rw [h20, h26, BitVec.slt, bv64_toInt_ofNat_lt t (by omega)]
        simp only [decide_eq_true_eq]; omega
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 427) := by
        dsimp only [st1, execInstrBr]
        rw [ite_eq_left hge]; simp only [MachineState.setPC, hpc']
        exact pc_bge_383_427
      have hst1_reg : ∀ r, st1.getReg r = st.getReg r := fun r => getReg_exec_bge st .x20 .x26 176 r
      have hst1_mem : ∀ a, rdW st1 a = rdW st a := fun a => rdW_exec_pure _ _ _ (mem_exec_bge ..)
      refine ⟨st1, (GuardedRunsLe.of_exact hbr).mono (by omega) (by simp [instructionCycles]), hp1,
        (hst1_reg .x19).trans h19, (hst1_reg .x26).trans h26, (hst1_reg .x27).trans h27,
        by simpa only [readI256, hst1_mem] using hacc,
        fun a ha ho => (hst1_mem a).trans (hm' a ha ho),
        fun r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h19' h20' =>
          (hst1_reg r).trans (hr' r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h19' h20')⟩
    | succ m ih =>
      intro t st hrem htj htk hpc' h19 h20 h26 h27 hacc hm' hr'
      have ht_lt : t < k := by omega
      have hk4 : k ≤ 4 := hk.2
      have ht4 : t < 4 := by omega
      have hj4 : j < 4 := by omega
      -- 383 not taken
      let a1 := execInstrBr st (.BGE .x20 .x26 176)
      have r383 := b_pure (regions := regions) st 383 _ (by decide) hpc' dec_383
      have hslt : (st.getReg .x20).slt (st.getReg .x26) = true := by
        rw [h20, h26]; simp only [BitVec.slt, decide_eq_true_eq]
        rw [bv64_toInt_ofNat_lt t (by omega), bv64_toInt_ofNat_lt k (by omega)]; omega
      have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 384) := by
        have hns : ¬¬(st.getReg .x20).slt (st.getReg .x26) := not_not.mpr hslt
        dsimp only [a1, execInstrBr]
        rw [ite_eq_right hns]; exact b_pc_adv st 383 hpc'
      -- 384..389: compute t0 = sb + 32 * lamIdx t j
      let a2 := execInstrBr a1 (.ADDI .x5 .x20 4095)
      let a3 := execInstrBr a2 (.MUL .x5 .x20 .x5)
      let a4 := execInstrBr a3 (.SRLI .x5 .x5 1)
      let a5 := execInstrBr a4 (.ADD .x5 .x5 .x19)
      let a6 := execInstrBr a5 (.SLLI .x5 .x5 5)
      let a7 := execInstrBr a6 (.ADD .x5 .x27 .x5)
      have pa2 : a2.pc = BitVec.ofNat 64 (4096 + 4 * 385) := (pc_exec_addi ..).trans (b_pc_adv a1 384 pa1)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 386) := (pc_exec_mul ..).trans (b_pc_adv a2 385 pa2)
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 387) := (pc_exec_srli ..).trans (b_pc_adv a3 386 pa3)
      have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 388) := (pc_exec_add ..).trans (b_pc_adv a4 387 pa4)
      have pa6 : a6.pc = BitVec.ofNat 64 (4096 + 4 * 389) := (pc_exec_slli ..).trans (b_pc_adv a5 388 pa5)
      have pa7 : a7.pc = BitVec.ofNat 64 (4096 + 4 * 390) := (pc_exec_add ..).trans (b_pc_adv a6 389 pa6)
      have ra1 := (((((b_pure (regions := regions) a1 384 _ (by decide) pa1 dec_384).thenDo
        (b_pure (regions := regions) a2 385 _ (by decide) pa2 dec_385)).thenDo
        (b_pure (regions := regions) a3 386 _ (by decide) pa3 dec_386)).thenDo
        (b_pure (regions := regions) a4 387 _ (by decide) pa4 dec_387)).thenDo
        (b_pure (regions := regions) a5 388 _ (by decide) pa5 dec_388)).thenDo
        (b_pure (regions := regions) a6 389 _ (by decide) pa6 dec_389)
      have ha7_keep : ∀ r : Reg, r ≠ .x5 → a7.getReg r = st.getReg r := fun r hr => by
        rw [getReg_exec_add_ne _ _ _ _ _ hr.symm, getReg_exec_slli_ne _ _ _ _ _ hr.symm,
          getReg_exec_add_ne _ _ _ _ _ hr.symm, getReg_exec_srli_ne _ _ _ _ _ hr.symm,
          getReg_exec_mul_ne _ _ _ _ _ hr.symm, getReg_exec_addi_ne _ _ _ _ _ hr.symm, getReg_exec_bge]
      have ha1_20 : a1.getReg .x20 = BitVec.ofNat 64 t := (getReg_exec_bge ..).trans h20
      have ha1_19 : a1.getReg .x19 = BitVec.ofNat 64 j := (getReg_exec_bge ..).trans h19
      have ha6_27 : a6.getReg .x27 = BitVec.ofNat 64 sb := by
        rw [getReg_exec_slli_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
          getReg_exec_srli_ne _ _ _ _ _ (by decide), getReg_exec_mul_ne _ _ _ _ _ (by decide),
          getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_bge, h27]
      have ha7_t0 : a7.getReg .x5 = BitVec.ofNat 64 (sb + 32 * lamIdx t j) := by
        have hv2 : a2.getReg .x5 = a1.getReg .x20 + signExtend12 4095 := gr_pc_eq (by decide)
        have hv3 : a3.getReg .x5 = a2.getReg .x20 * a2.getReg .x5 := gr_pc_eq (by decide)
        have hv4 : a4.getReg .x5 = a3.getReg .x5 >>> (1#6).toNat := gr_pc_eq (by decide)
        have hv5 : a5.getReg .x5 = a4.getReg .x5 + a4.getReg .x19 := gr_pc_eq (by decide)
        have hv6 : a6.getReg .x5 = a5.getReg .x5 <<< (5#6).toNat := gr_pc_eq (by decide)
        have hv7 : a7.getReg .x5 = a6.getReg .x27 + a6.getReg .x5 := gr_pc_eq (by decide)
        have ha2_20 : a2.getReg .x20 = BitVec.ofNat 64 t := (getReg_exec_addi_ne _ _ _ _ _ (by decide)).trans ha1_20
        have ha4_19 : a4.getReg .x19 = BitVec.ofNat 64 j := by
          rw [getReg_exec_srli_ne _ _ _ _ _ (by decide), getReg_exec_mul_ne _ _ _ _ _ (by decide),
            getReg_exec_addi_ne _ _ _ _ _ (by decide), ha1_19]
        rw [hv7, hv6, hv5, hv4, hv3, hv2, ha6_27, ha4_19, ha2_20, ha1_20,
          show (1#6).toNat = 1 by decide, show (5#6).toNat = 5 by decide,
          bv64_lam_off t j (by omega) ht4, bv64_add_nat]
      have hli_lt : lamIdx t j < 6 := by
        unfold lamIdx; interval_cases t <;> interval_cases j <;> first | decide | omega
      -- 390..393: load LAM[t][j] into a0..a3
      obtain ⟨a8, rld, pa8, hm8, ha8_10, ha8_11, ha8_12, ha8_13, hr8⟩ :=
        run_ld256_a hsb hperm (idx := 390) (rs1 := .x5) (base := 288) (soff := 32 * lamIdx t j)
          (by decide) pa7 ha7_t0 (by unfold SCRATCH_BYTES; omega) (by omega) (by decide)
          rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide)
          dec_390 dec_391 dec_392 dec_393
      have ha7_mem : a7.mem = st.mem := by
        rw [mem_exec_add, mem_exec_slli, mem_exec_add, mem_exec_srli, mem_exec_mul, mem_exec_addi, mem_exec_bge]
      have hlam_eq : toI256 (a8.getReg .x10) (a8.getReg .x11) (a8.getReg .x12) (a8.getReg .x13) = bLam G t j := by
        rw [ha8_10, ha8_11, ha8_12, ha8_13]
        have hm_eq : ∀ d, d < 4 → rdW a7 (lamAddr sb t j 0 + 8 * d) = rdW s (lamAddr sb t j 0 + 8 * d) := by
          intro d hd
          rw [rdW_of_mem_eq ha7_mem,
            hm' _ (by unfold lamAddr; omega) (Or.inl (by unfold lamAddr; omega)),
            hs7_out _ (by unfold lamAddr; omega) (Or.inl (by unfold lamAddr; omega))
              ⟨by unfold lamAddr; omega, by unfold lamAddr; omega, by unfold lamAddr; omega, by unfold lamAddr; omega⟩]
        have hread := readI256_eq_of_words
          (by simpa using hm_eq 0 (by decide)) (by simpa using hm_eq 1 (by decide))
          (by simpa using hm_eq 2 (by decide)) (by simpa using hm_eq 3 (by decide))
        have hbase_eq : sb + 32 * lamIdx t j + 288 = lamAddr sb t j 0 := by unfold lamAddr; omega
        rw [hbase_eq]
        simpa [readI256, lamAddr, Nat.add_assoc] using hread.trans (hLam t j (by omega) ht_lt (Or.inl ht_lt))
      -- 394..399: load X[t] into a4 and sign-extend to a4..a7
      let a9 := execInstrBr a8 (.SLLI .x5 .x20 3)
      let a10 := execInstrBr a9 (.ADD .x5 .x27 .x5)
      let a11 := execInstrBr a10 (.LD .x14 .x5 480)
      let a12 := execInstrBr a11 (.SRAI .x15 .x14 63)
      let a13 := execInstrBr a12 (.ADDI .x16 .x15 0)
      let a14 := execInstrBr a13 (.ADDI .x17 .x15 0)
      have pa9 : a9.pc = BitVec.ofNat 64 (4096 + 4 * 395) := (pc_exec_slli ..).trans (b_pc_adv a8 394 pa8)
      have pa10 : a10.pc = BitVec.ofNat 64 (4096 + 4 * 396) := (pc_exec_add ..).trans (b_pc_adv a9 395 pa9)
      have pa11 : a11.pc = BitVec.ofNat 64 (4096 + 4 * 397) := (pc_exec_ld ..).trans (b_pc_adv a10 396 pa10)
      have pa12 : a12.pc = BitVec.ofNat 64 (4096 + 4 * 398) := (pc_exec_srai ..).trans (b_pc_adv a11 397 pa11)
      have pa13 : a13.pc = BitVec.ofNat 64 (4096 + 4 * 399) := (pc_exec_addi ..).trans (b_pc_adv a12 398 pa12)
      have pa14 : a14.pc = BitVec.ofNat 64 (4096 + 4 * 400) := (pc_exec_addi ..).trans (b_pc_adv a13 399 pa13)
      have ha10_5 : a10.getReg .x5 + signExtend12 480 = BitVec.ofNat 64 (xAddr sb t) := by
        have hv9 : a9.getReg .x5 = a8.getReg .x20 <<< (3#6).toNat := gr_pc_eq (by decide)
        have hv10 : a10.getReg .x5 = a9.getReg .x27 + a9.getReg .x5 := gr_pc_eq (by decide)
        have h8_20 : a8.getReg .x20 = BitVec.ofNat 64 t := (hr8 _ (by decide) (by decide) (by decide) (by decide)).trans ((ha7_keep .x20 (by decide)).trans h20)
        have h8_27 : a8.getReg .x27 = BitVec.ofNat 64 sb := (hr8 _ (by decide) (by decide) (by decide) (by decide)).trans ((ha7_keep .x27 (by decide)).trans h27)
        have h9_27 : a9.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_slli_ne _ _ _ _ _ (by decide)).trans h8_27
        have h5 : a10.getReg .x5 = BitVec.ofNat 64 (sb + 8 * t) := by
          rw [hv10, hv9, h9_27, h8_20, show (3#6).toNat = 3 by decide, bv64_slli_lt t 3 (by decide) (by omega), bv64_add_nat]
          congr 1; omega
        rw [h5]; exact (bv64_add_off (sb + 8 * t) 480 (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (by unfold xAddr; omega))
      have rx_step := ((b_pure (regions := regions) a8 394 _ (by decide) pa8 dec_394).thenDo
        (b_pure (regions := regions) a9 395 _ (by decide) pa9 dec_395)).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pa10 dec_396 ha10_5
          (by unfold MEMORY_BYTES; unfold xAddr; omega) (by unfold xAddr; omega)
          (by unfold xAddr; rw [hsbb, show scratchBase p k + 480 + 8 * t = scratchBase p k + (480 + 8 * t) by omega]
              exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))
      have rsx_step := ((b_pure (regions := regions) a11 397 _ (by decide) pa11 dec_397).thenDo
        (b_pure (regions := regions) a12 398 _ (by decide) pa12 dec_398)).thenDo
        (b_pure (regions := regions) a13 399 _ (by decide) pa13 dec_399)
      have ha10_mem : a10.mem = st.mem := by rw [mem_exec_add, mem_exec_slli, hm8, ha7_mem]
      have hxt_w : a11.getReg .x14 = rdW s (xAddr sb t) := by
        rw [b_ld_val a10 .x14 .x5 480 (xAddr sb t) ha10_5 (by decide), rdW_of_mem_eq ha10_mem,
          hm' _ (by unfold xAddr; omega) (Or.inl (by unfold xAddr; omega)),
          hs7_out _ (by unfold xAddr; omega) (Or.inl (by unfold xAddr; omega))
            ⟨by unfold xAddr; omega, by unfold xAddr; omega, by unfold xAddr; omega, by unfold xAddr; omega⟩]
      have hx_i256 : toI256 (a14.getReg .x14) (a14.getReg .x15) (a14.getReg .x16) (a14.getReg .x17) = x ⟨t, ht_lt⟩ := by
        have h12_14 : a12.getReg .x14 = rdW s (xAddr sb t) := (getReg_exec_srai_ne _ _ _ _ _ (by decide)).trans hxt_w
        have h12_15 : a12.getReg .x15 = (rdW s (xAddr sb t)).sshiftRight 63 := by
          rw [show a12.getReg .x15 = (a11.getReg .x14).sshiftRight (63#6).toNat from gr_pc_eq (by decide), hxt_w]; rfl
        have h13_15 : a13.getReg .x15 = (rdW s (xAddr sb t)).sshiftRight 63 := (getReg_exec_addi_ne _ _ _ _ _ (by decide)).trans h12_15
        have h14 : a14.getReg .x14 = rdW s (xAddr sb t) := by
          rw [getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide), h12_14]
        have h15 : a14.getReg .x15 = (rdW s (xAddr sb t)).sshiftRight 63 := by
          rw [getReg_exec_addi_ne _ _ _ _ _ (by decide), h13_15]
        have h16 : a14.getReg .x16 = (rdW s (xAddr sb t)).sshiftRight 63 := by
          rw [getReg_exec_addi_ne _ _ _ _ _ (by decide),
            show a13.getReg .x16 = a12.getReg .x15 + signExtend12 0 from gr_pc_eq (by decide), h12_15]
          simp [signExtend12]
        have h17 : a14.getReg .x17 = (rdW s (xAddr sb t)).sshiftRight 63 := by
          rw [show a14.getReg .x17 = a13.getReg .x15 + signExtend12 0 from gr_pc_eq (by decide), h13_15]
          simp [signExtend12]
        rw [h14, h15, h16, h17, toI256_sext64]; exact hX.1 ⟨t, ht_lt⟩
      have ha14_lam : toI256 (a14.getReg .x10) (a14.getReg .x11) (a14.getReg .x12) (a14.getReg .x13) = bLam G t j := by
        have hk' : ∀ r : Reg, r ≠ .x5 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → a14.getReg r = a8.getReg r := by
          intro r h5 h14 h15 h16 h17
          rw [getReg_exec_addi_ne _ _ _ _ _ h17.symm, getReg_exec_addi_ne _ _ _ _ _ h16.symm,
            getReg_exec_srai_ne _ _ _ _ _ h15.symm, getReg_exec_ld_ne _ _ _ _ _ h14.symm,
            getReg_exec_add_ne _ _ _ _ _ h5.symm, getReg_exec_slli_ne _ _ _ _ _ h5.symm]
        rw [hk' .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
          hk' .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
          hk' .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
          hk' .x13 (by decide) (by decide) (by decide) (by decide) (by decide), hlam_eq]
      -- 400: JAL ra, mul256
      let a15 := execInstrBr a14 (.JAL .x1 1024)
      have r400 := b_pure (regions := regions) a14 400 _ (by decide) pa14 dec_400
      have pa15 : a15.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
        dsimp only [a15, execInstrBr, MachineState.setPC]; rw [pa14]; exact pc_jal_400_656
      have hra15 : a15.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 401) := by
        dsimp [a15, execInstrBr]; simp only [MachineState.getReg_setReg_eq, MachineState.getReg_setPC, show (Reg.x1 : Reg) ≠ .x0 by decide, ↓reduceIte]
        exact b_pc_adv a14 400 pa14
      obtain ⟨a16, rmul, pa16, hm16, hmul_u, hr16⟩ := run_mul256 (regions := regions) a15 pa15
      have pa16' : a16.pc = BitVec.ofNat 64 (4096 + 4 * 401) := by
        rw [pa16, hra15]; exact even_pc_mask (by omega) (by omega)
      have hprod : toI256 (a16.getReg .x10) (a16.getReg .x11) (a16.getReg .x12) (a16.getReg .x13) =
          bLam G t j * x ⟨t, ht_lt⟩ := by
        have h1 : toI256 (a15.getReg .x10) (a15.getReg .x11) (a15.getReg .x12) (a15.getReg .x13) = bLam G t j := by
          rw [getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide), ha14_lam]
        have h2 : toI256 (a15.getReg .x14) (a15.getReg .x15) (a15.getReg .x16) (a15.getReg .x17) = x ⟨t, ht_lt⟩ := by
          rw [getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide), hx_i256]
        have hm := toI256_mul_of_bounds hmul_u (by
          rw [h1, h2]; exact lt_of_le_of_lt (hterm_bd ⟨t, ht_lt⟩ (by show j < t; omega)) (by unfold HALF256; norm_num))
        rw [h1, h2] at hm; exact hm
      -- 401..426: load T0, add256, store T0, s4 := t + 1, jal zero, ec_loop
      have ha16_27 : a16.getReg .x27 = BitVec.ofNat 64 sb := by
        rw [hr16 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        rw [getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide),
          getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_srai_ne _ _ _ _ _ (by decide),
          getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
          getReg_exec_slli_ne _ _ _ _ _ (by decide),
          hr8 _ (by decide) (by decide) (by decide) (by decide), ha7_keep .x27 (by decide), h27]
      have hm_eq_st : a16.mem = st.mem := by
        rw [hm16, mem_exec_jal, mem_exec_addi, mem_exec_addi, mem_exec_srai, mem_exec_ld, ha10_mem]
      have hacc_a16 : readI256 a16 (t0Addr sb 0) = psum t := by
        have hma : ∀ a, rdW a16 a = rdW st a := fun a => rdW_of_mem_eq hm_eq_st a
        simpa only [readI256, hma] using hacc
      have hbd1' : |psum t| ≤ 3 * (5 * 2 ^ 107 : Int) := by
        have hcnt : ((t - (j + 1) : Nat) : Int) ≤ 3 := by omega
        exact le_trans (hpsum_bd t htk) (mul_le_mul_of_nonneg_right hcnt (by norm_num))
      obtain ⟨d3, r_tail, pd3, hd3_acc0, hd3_mem0, hd3_keep0, hd3_20_0⟩ :=
        ec_loop_add_store (regions := regions) (t := t) a16 hsb hperm pa16' ha16_27 hacc_a16 hprod
          hbd1' (hterm_bd ⟨t, ht_lt⟩ (by show j < t; omega))
      have hd3_acc : readI256 d3 (t0Addr sb 0) = psum (t + 1) := by
        rw [hd3_acc0]
        dsimp only [psum]
        have hfil : Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t + 1) =
            insert (⟨t, ht_lt⟩ : Fin k) (Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < t)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfil, Finset.sum_insert (by simp), add_comm]
      have hd3_mem : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW d3 a = rdW s7 a := fun a ha ho => by
        rw [hd3_mem0 a ha ho, rdW_of_mem_eq hm_eq_st a]; exact hm' a ha ho
      have hd3_keep : ∀ r : Reg, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
          r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
          r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
          r ≠ .x20 → d3.getReg r = st.getReg r := by
        intro r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h20'
        rw [hd3_keep0 r h5 h6 h7 h28 h29 h30 h20',
          hr16 r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31,
          getReg_exec_jal_ne _ _ _ _ h1.symm,
          getReg_exec_addi_ne _ _ _ _ _ h17.symm, getReg_exec_addi_ne _ _ _ _ _ h16.symm,
          getReg_exec_srai_ne _ _ _ _ _ h15.symm, getReg_exec_ld_ne _ _ _ _ _ h14.symm,
          getReg_exec_add_ne _ _ _ _ _ h5.symm, getReg_exec_slli_ne _ _ _ _ _ h5.symm,
          hr8 r h10 h11 h12 h13, ha7_keep r h5]
      have hd3_19 : d3.getReg .x19 = BitVec.ofNat 64 j := by
        rw [hd3_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h19
      have hd3_20 : d3.getReg .x20 = BitVec.ofNat 64 (t + 1) := by
        rw [hd3_20_0,
          hr16 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_addi_ne _ _ _ _ _ (by decide),
          getReg_exec_addi_ne _ _ _ _ _ (by decide), getReg_exec_srai_ne _ _ _ _ _ (by decide),
          getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne _ _ _ _ _ (by decide),
          getReg_exec_slli_ne _ _ _ _ _ (by decide),
          hr8 _ (by decide) (by decide) (by decide) (by decide), ha7_keep .x20 (by decide), h20]
        exact (BitVec.ofNat_add t 1).symm
      have hd3_26 : d3.getReg .x26 = BitVec.ofNat 64 k := by
        rw [hd3_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h26
      have hd3_27 : d3.getReg .x27 = BitVec.ofNat 64 sb := by
        rw [hd3_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact h27
      have r_iter_raw := ((((((r383.thenDo ra1).thenDo rld).thenDo rx_step).thenDo rsx_step).thenDo r400).thenDo rmul).thenDo r_tail
      have r_iter : GuardedRunsLe regions image st d3 96 112 :=
        (GuardedRunsLe.of_exact r_iter_raw).mono (by omega) (by simp only [instructionCycles]; omega)
      obtain ⟨st', r_rest, pst', h19', h26', h27', hacc', hm_f, hr_f⟩ :=
        ih (t + 1) d3 (by omega) (by omega) (by omega) pd3 hd3_19 hd3_20 hd3_26 hd3_27 hd3_acc hd3_mem
          (fun r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h19' h20' => by
            rw [hd3_keep r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h20']
            exact hr' r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h19' h20')
      exact ⟨st', (r_iter.thenDo r_rest).mono (by omega) (by omega),
        pst', h19', h26', h27', hacc', hm_f, hr_f⟩
  have hpsum_init : psum (j + 1) = 0 := by
    dsimp only [psum]
    have : Finset.univ.filter (fun u : Fin k => j < u.val ∧ u.val < j + 1) = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
    rw [this]; rfl
  obtain ⟨e0, r_loop, pe0, he0_19, he0_26, he0_27, he0_acc, he0_mem, he0_reg⟩ :=
    hloop (k - (j + 1)) (j + 1) s7 rfl (le_refl _) (by omega) p7 hs7_19 hs7_20 hs7_26 hs7_27
      (hs7_t0.trans hpsum_init.symm)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
  -- `ec_done`: 427..430 load T0 into a0..a3
  obtain ⟨e1, rld_t0, pe1, hm_e1, he1_10, he1_11, he1_12, he1_13, hr_e1⟩ :=
    run_ld256_a hsb hperm (idx := 427) (rs1 := .x27) (base := 544) (soff := 0)
      (by decide) pe0 (by rw [Nat.add_zero]; exact he0_27)
      (by unfold SCRATCH_BYTES; omega) (by decide) (by decide)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide)
      dec_427 dec_428 dec_429 dec_430
  have he1_val : toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) = num := by
    rw [he1_10, he1_11, he1_12, he1_13]
    have hnum_eq : psum k = num := by
      dsimp only [psum, num]; congr 1; ext u; simp [u.isLt]
    simpa [readI256, t0Addr, Nat.add_assoc, hnum_eq] using he0_acc
  -- 431..442: inline negate `a0..a3`
  have hnum_bd : |num| ≤ 3 * (5 * 2 ^ 107) := by
    have hnum_eq : psum k = num := by
      dsimp only [psum, num]; congr 1; ext u; simp [u.isLt]
    rw [← hnum_eq]
    calc |psum k| ≤ ((k - (j + 1) : Nat) : Int) * (5 * 2 ^ 107) := hpsum_bd k le_rfl
      _ ≤ 3 * (5 * 2 ^ 107) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast (show k - (j + 1) ≤ 3 by omega)
  obtain ⟨n12, r_neg, pn12, hn12_mem_e1, hneg_val, hn12_keep⟩ :=
    ec_done_neg (regions := regions) e1 pe1 he1_val hnum_bd
  -- 443..449: load D[j+1] into a4..a7
  have hn12_19 : n12.getReg .x19 = BitVec.ofNat 64 j := by
    rw [hn12_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hr_e1 .x19 (by decide) (by decide) (by decide) (by decide), he0_19]
  have hn12_27 : n12.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [hn12_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hr_e1 .x27 (by decide) (by decide) (by decide) (by decide), he0_27]
  have hn12_mem_e0 : n12.mem = e0.mem := hn12_mem_e1.trans hm_e1
  have hn12_D : HasD n12 sb k G := fun m hm => by
    have hmw : ∀ d, d < 4 → rdW n12 (dAddr sb m 0 + 8 * d) = rdW s (dAddr sb m 0 + 8 * d) := fun d hd => by
      rw [rdW_of_mem_eq hn12_mem_e0,
        he0_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)),
        hs7_out _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega))
          ⟨by unfold dAddr; omega, by unfold dAddr; omega, by unfold dAddr; omega, by unfold dAddr; omega⟩]
    rw [readI256_eq_of_words (by simpa using hmw 0 (by decide)) (by simpa using hmw 1 (by decide))
      (by simpa using hmw 2 (by decide)) (by simpa using hmw 3 (by decide))]
    exact hD m hm
  obtain ⟨f7, r_ldD, pf7, hf7_mem, hf7_D, hf7_keep⟩ :=
    ec_done_ldD (regions := regions) n12 hj hk.2 hsb hperm pn12 hn12_19 hn12_27 hn12_D
  have hf3_mem_e0 : f7.mem = e0.mem := hf7_mem.trans hn12_mem_e0
  have hf7_n : toI256 (f7.getReg .x10) (f7.getReg .x11) (f7.getReg .x12) (f7.getReg .x13) = -num := by
    rw [hf7_keep .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      hf7_keep .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      hf7_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hf7_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide), hneg_val]
  -- 450: JAL ra, round_div_s256
  let f8 := execInstrBr f7 (.JAL .x1 1368)
  have r450 := b_pure (regions := regions) f7 450 _ (by decide) pf7 dec_450
  have pf8 : f8.pc = BitVec.ofNat 64 (4096 + 4 * 792) := by
    dsimp only [f8, execInstrBr, MachineState.setPC]; rw [pf7]; exact pc_jal_450_792
  have hrf8 : f8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 451) := by
    dsimp [f8, execInstrBr]; simp only [MachineState.getReg_setReg_eq, MachineState.getReg_setPC, show (Reg.x1 : Reg) ≠ .x0 by decide, ↓reduceIte]
    exact b_pc_adv f7 450 pf7
  obtain ⟨g0, r_div, pg0, hm_g0, hg0_q, hr_g0⟩ :=
    run_round_div_s256 (regions := regions) f8 pf8
      (by rw [getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide), hf7_D]; exact hDpos)
      (by have := abs_le.mp hnum_bd; rw [getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), hf7_n]; unfold HALF256; omega)
      (by have := abs_le.mp hnum_bd; rw [getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
            getReg_exec_jal_ne _ _ _ _ (by decide), hf7_n]; unfold HALF256; omega)
  have pg0' : g0.pc = BitVec.ofNat 64 (4096 + 4 * 451) := by
    rw [pg0, hrf8]; exact even_pc_mask (by omega) (by omega)
  have hg0_res : g0.getReg .x10 = BitVec.ofInt 64 res := by
    have hq_eq : toI256 (g0.getReg .x10) (g0.getReg .x11) (g0.getReg .x12) (g0.getReg .x13) = res := by
      have hf8_n : toI256 (f8.getReg .x10) (f8.getReg .x11) (f8.getReg .x12) (f8.getReg .x13) = -num := by
        rw [getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
          getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide), hf7_n]
      have hf8_D : toI256 (f8.getReg .x14) (f8.getReg .x15) (f8.getReg .x16) (f8.getReg .x17) = bD G (j + 1) := by
        rw [getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide),
          getReg_exec_jal_ne _ _ _ _ (by decide), getReg_exec_jal_ne _ _ _ _ (by decide), hf7_D]
      rw [hf8_n, hf8_D] at hg0_q; exact hg0_q
    have hmod := toI256_mod_eq (g0.getReg .x10) (g0.getReg .x11) (g0.getReg .x12) (g0.getReg .x13)
    rw [hq_eq] at hmod
    have h64 : ((g0.getReg .x10).toNat : Int) % (2 ^ 64 : Int) = res % (2 ^ 64 : Int) := by
      have hdvd : (2 ^ 64 : Int) ∣ (B256 : Int) := by unfold B256; decide
      have hm := congrArg (· % (2 ^ 64 : Int)) hmod
      rw [Int.emod_emod_of_dvd _ hdvd, Int.emod_emod_of_dvd _ hdvd] at hm
      unfold toU256 B64 at hm
      have hlt := (g0.getReg .x10).isLt
      omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have hlt := (g0.getReg .x10).isLt
    change (g0.getReg .x10).toNat = (res % (2 ^ 64 : Int)).toNat
    omega
  -- Epilogue: 451..455 restore s2, s3, s4, ra and ret
  have hg0_27 : g0.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [hr_g0 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      getReg_exec_jal_ne _ _ _ _ (by decide),
      hf7_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide), hn12_27]
  have hm_g0_s7 : ∀ a, rdW g0 a = rdW e0 a := fun a =>
    rdW_of_mem_eq (by rw [hm_g0, mem_exec_jal, hf3_mem_e0]) a
  have hsaved : ∀ off, off = 576 ∨ off = 608 ∨ off = 624 ∨ off = 632 →
      rdW g0 (sb + off) =
        if off = 608 then s.getReg .x1
        else if off = 624 then s.getReg .x19
        else if off = 632 then s.getReg .x20
        else s.getReg .x18 := by
    intro off hoff
    rw [hm_g0_s7, he0_mem _ (by omega) (Or.inr (by omega)), hs7_mem _ (by omega)]
    rcases hoff with rfl | rfl | rfl | rfl <;> split_ifs <;> first | rfl | omega
  obtain ⟨g5, r_epi, hg5_pc, hg5_10, hg5_m, hg5_reg⟩ :=
    ec_done_epi (regions := regions) s g0 hsb hperm pg0' hg0_27 hg0_res hsaved
      (fun r h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h8 h9 h1 h18 h19 h20 => by
        rw [hr_g0 r h10 h11 h12 h13 h14 h15 h16 h17 h1 h5 h6 h7 h28 h29 h30 h31 h8 h9 h18,
          getReg_exec_jal_ne _ _ _ _ h1.symm,
          hf7_keep r h5 h14 h15 h16 h17,
          hn12_keep r h5 h6 h10 h11 h12 h13,
          hr_e1 r h10 h11 h12 h13,
          he0_reg r h1 h10 h11 h12 h13 h14 h15 h16 h17 h5 h6 h7 h28 h29 h30 h31 h19 h20,
          hs7_keep r h19 h20])
  have hg5_mem : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW g5 a = rdW s a := by
    intro a ha ho
    rw [rdW_of_mem_eq hg5_m a, hm_g0_s7, he0_mem a ha (by omega), hs7_mem a ha]
    repeat rw [ite_eq_right (by omega)]
  have r_tot := (((((GuardedRunsLe.of_exact r_pre).thenDo r_loop).thenDo
    (GuardedRunsLe.of_exact rld_t0)).thenDo (GuardedRunsLe.of_exact r_neg)).thenDo
    (GuardedRunsLe.of_exact r_ldD)).thenDo
    ((GuardedRunsLe.of_exact r450).thenDo r_div |>.thenDo (GuardedRunsLe.of_exact r_epi))
  exact ⟨g5, r_tot.mono (by omega) (by simp only [instructionCycles]; omega),
    hg5_pc, hg5_10, hg5_reg, hg5_mem⟩

end HermiteSVP.Dim4
