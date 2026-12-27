import Submission.W6.W6ExecBase

/-!
# Wave-6 Fast Straight-Line ALU Block Runner & Multi-Word Arithmetic Primitives (`W6AluFast`)

Provides zero-blowup, O(1)-frame execution of arbitrary contiguous ALU instruction slices:
1. `isAluInstr`, `aluDestReg`, `aluCycles`, `execAlu1`, `execAluList`:
   - `w6_cps_alu_slice`: proves `Cps` for ANY contiguous ALU slice in ONE line (no intermediate `setPC`,
     no `cps_chain` chains!).
   - `getMem_execAluList`: memory is IDENTICALLY preserved (`rfl` / 1 rewrite) across any ALU slice!
   - `getReg_execAluList_not_written`: any register not in `ops.filterMap aluDestReg` is IDENTICALLY preserved!
2. Contiguous block-slice code fetchers for `blkFloatMath`, `blkFp128Prep`, `blkFp128Enum`, `blkEuclid128`.
3. Pure multi-word (`u128`, `s128`, `u192`, `s192`) bit-vector arithmetic lemmas for `W6ExecFloat`,
   `W6ExecPrep`, `W6ExecEnum`, and `W6ExecEuclid`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.W6.AluFast

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase

/-! ## Section 1: Pure ALU Straight-Line Execution Engine -/

theorem getReg_setReg_ite (s : State) (r1 r2 : Reg) (v : Word) :
    (s.setReg r1 v).getReg r2 = if r2 = .x0 then 0#64 else if r2 = r1 then v else s.getReg r2 := by
  by_cases h2 : r2 = .x0
  · subst h2; simp
  · by_cases h1 : r2 = r1
    · subst h1; simp [h2, getReg_setReg_self s r2 h2]
    · simp [h2, h1, getReg_setReg_ne s r1 r2 (Ne.symm h1)]

def isAluInstr : Instr → Bool
  | .LUI _ _ | .ADDI _ _ _ | .ADD _ _ _ | .SUB _ _ _
  | .MUL _ _ _ | .MULH _ _ _ | .MULHU _ _ _ | .MULHSU _ _ _
  | .DIV _ _ _ | .DIVU _ _ _ | .REM _ _ _ | .REMU _ _ _
  | .SLLI _ _ _ | .SRLI _ _ _ | .SRAI _ _ _ | .SLL _ _ _ | .SRL _ _ _
  | .OR _ _ _ | .AND _ _ _ | .XOR _ _ _ | .ORI _ _ _ | .ANDI _ _ _ | .XORI _ _ _
  | .SLTU _ _ _ => true
  | _ => false

def aluDestReg : Instr → Option Reg
  | .LUI rd _ | .ADDI rd _ _ | .ADD rd _ _ | .SUB rd _ _
  | .MUL rd _ _ | .MULH rd _ _ | .MULHU rd _ _ | .MULHSU rd _ _
  | .DIV rd _ _ | .DIVU rd _ _ | .REM rd _ _ | .REMU rd _ _
  | .SLLI rd _ _ | .SRLI rd _ _ | .SRAI rd _ _ | .SLL rd _ _ | .SRL rd _ _
  | .OR rd _ _ | .AND rd _ _ | .XOR rd _ _ | .ORI rd _ _ | .ANDI rd _ _ | .XORI rd _ _
  | .SLTU rd _ _ => some rd
  | _ => none

def aluCycles1 : Instr → Nat
  | .MUL _ _ _ | .MULH _ _ _ | .MULHU _ _ _ | .MULHSU _ _ _ => 2
  | .DIV _ _ _ | .DIVU _ _ _ | .REM _ _ _ | .REMU _ _ _ => 4
  | _ => 1

def aluCycles : List Instr → Nat
  | [] => 0
  | op :: rest => aluCycles1 op + aluCycles rest

def execAlu1 (s : State) : Instr → State
  | .LUI rd imm => s.setReg rd ((imm.zeroExtend 32 <<< 12).signExtend 64)
  | .ADDI rd rs imm => s.setReg rd (s.getReg rs + signExtend12 imm)
  | .ADD rd rs1 rs2 => s.setReg rd (s.getReg rs1 + s.getReg rs2)
  | .SUB rd rs1 rs2 => s.setReg rd (s.getReg rs1 - s.getReg rs2)
  | .MUL rd rs1 rs2 => s.setReg rd (s.getReg rs1 * s.getReg rs2)
  | .MULH rd rs1 rs2 => s.setReg rd (rv64_mulh (s.getReg rs1) (s.getReg rs2))
  | .MULHU rd rs1 rs2 => s.setReg rd (rv64_mulhu (s.getReg rs1) (s.getReg rs2))
  | .MULHSU rd rs1 rs2 => s.setReg rd (rv64_mulhsu (s.getReg rs1) (s.getReg rs2))
  | .DIV rd rs1 rs2 => s.setReg rd (rv64_div (s.getReg rs1) (s.getReg rs2))
  | .DIVU rd rs1 rs2 => s.setReg rd (rv64_divu (s.getReg rs1) (s.getReg rs2))
  | .REM rd rs1 rs2 => s.setReg rd (rv64_rem (s.getReg rs1) (s.getReg rs2))
  | .REMU rd rs1 rs2 => s.setReg rd (rv64_remu (s.getReg rs1) (s.getReg rs2))
  | .SLLI rd rs sh => s.setReg rd (s.getReg rs <<< sh.toNat)
  | .SRLI rd rs sh => s.setReg rd (s.getReg rs >>> sh.toNat)
  | .SRAI rd rs sh => s.setReg rd (BitVec.sshiftRight (s.getReg rs) sh.toNat)
  | .SLL rd rs1 rs2 => s.setReg rd (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64))
  | .SRL rd rs1 rs2 => s.setReg rd (s.getReg rs1 >>> ((s.getReg rs2).toNat % 64))
  | .OR rd rs1 rs2 => s.setReg rd (s.getReg rs1 ||| s.getReg rs2)
  | .AND rd rs1 rs2 => s.setReg rd (s.getReg rs1 &&& s.getReg rs2)
  | .XOR rd rs1 rs2 => s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)
  | .ORI rd rs imm => s.setReg rd (s.getReg rs ||| signExtend12 imm)
  | .ANDI rd rs imm => s.setReg rd (s.getReg rs &&& signExtend12 imm)
  | .XORI rd rs imm => s.setReg rd (s.getReg rs ^^^ signExtend12 imm)
  | .SLTU rd rs1 rs2 => s.setReg rd (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64)
  | _ => s

def aluVal (s : State) : Instr → Word
  | .LUI _ imm => (imm.zeroExtend 32 <<< 12).signExtend 64
  | .ADDI _ rs imm => s.getReg rs + signExtend12 imm
  | .ADD _ rs1 rs2 => s.getReg rs1 + s.getReg rs2
  | .SUB _ rs1 rs2 => s.getReg rs1 - s.getReg rs2
  | .MUL _ rs1 rs2 => s.getReg rs1 * s.getReg rs2
  | .MULH _ rs1 rs2 => rv64_mulh (s.getReg rs1) (s.getReg rs2)
  | .MULHU _ rs1 rs2 => rv64_mulhu (s.getReg rs1) (s.getReg rs2)
  | .MULHSU _ rs1 rs2 => rv64_mulhsu (s.getReg rs1) (s.getReg rs2)
  | .DIV _ rs1 rs2 => rv64_div (s.getReg rs1) (s.getReg rs2)
  | .DIVU _ rs1 rs2 => rv64_divu (s.getReg rs1) (s.getReg rs2)
  | .REM _ rs1 rs2 => rv64_rem (s.getReg rs1) (s.getReg rs2)
  | .REMU _ rs1 rs2 => rv64_remu (s.getReg rs1) (s.getReg rs2)
  | .SLLI _ rs sh => s.getReg rs <<< sh.toNat
  | .SRLI _ rs sh => s.getReg rs >>> sh.toNat
  | .SRAI _ rs sh => BitVec.sshiftRight (s.getReg rs) sh.toNat
  | .SLL _ rs1 rs2 => s.getReg rs1 <<< ((s.getReg rs2).toNat % 64)
  | .SRL _ rs1 rs2 => s.getReg rs1 >>> ((s.getReg rs2).toNat % 64)
  | .OR _ rs1 rs2 => s.getReg rs1 ||| s.getReg rs2
  | .AND _ rs1 rs2 => s.getReg rs1 &&& s.getReg rs2
  | .XOR _ rs1 rs2 => s.getReg rs1 ^^^ s.getReg rs2
  | .ORI _ rs imm => s.getReg rs ||| signExtend12 imm
  | .ANDI _ rs imm => s.getReg rs &&& signExtend12 imm
  | .XORI _ rs imm => s.getReg rs ^^^ signExtend12 imm
  | .SLTU _ rs1 rs2 => if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64
  | _ => 0#64

theorem getReg_execAlu1_ite (s : State) (op : Instr) (r : Reg) :
    (execAlu1 s op).getReg r =
      match aluDestReg op with
      | none => s.getReg r
      | some rd => if r = .x0 then 0#64 else if r = rd then aluVal s op else s.getReg r := by
  cases op <;> simp only [execAlu1, aluDestReg, aluVal, getReg_setReg_ite]

def execAluList (s : State) : List Instr → State
  | [] => s
  | op :: rest => execAluList (execAlu1 s op) rest

@[simp] theorem execAlu1_setPC_comm (s : State) (pc : Word) (op : Instr) :
    execAlu1 (s.setPC pc) op = (execAlu1 s op).setPC pc := by
  cases op <;> (simp only [execAlu1, setPC_setReg_comm]; try simp [getReg_setPC])

@[simp] theorem execAluList_setPC_comm (s : State) (pc : Word) (ops : List Instr) :
    execAluList (s.setPC pc) ops = (execAluList s ops).setPC pc := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [execAluList, execAlu1_setPC_comm, ih]

@[simp] theorem getMem_execAlu1 (s : State) (op : Instr) (a : Word) :
    (execAlu1 s op).getMem a = s.getMem a := by
  cases op <;> simp only [execAlu1, getMem_setReg]

@[simp] theorem getMem_execAluList (s : State) (ops : List Instr) (a : Word) :
    (execAluList s ops).getMem a = s.getMem a := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => rw [execAluList, ih, getMem_execAlu1]

theorem mem_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem mem_execAlu1 (s : State) (op : Instr) : (execAlu1 s op).mem = s.mem := by
  cases op <;> simp only [execAlu1, mem_setReg]

theorem mem_execAluList (s : State) (ops : List Instr) : (execAluList s ops).mem = s.mem := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => rw [execAluList, ih, mem_execAlu1]

theorem getReg_execAlu1_ne (s : State) (op : Instr) (r : Reg)
    (hne : aluDestReg op ≠ some r) :
    (execAlu1 s op).getReg r = s.getReg r := by
  cases op <;> simp only [aluDestReg, Option.some.injEq, ne_eq] at hne <;>
    simp only [execAlu1] <;>
    first | rfl | exact getReg_setReg_ne s _ r hne _

theorem getReg_execAluList_not_mem (s : State) (ops : List Instr) (r : Reg)
    (hnm : r ∉ ops.filterMap aluDestReg) :
    (execAluList s ops).getReg r = s.getReg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [execAluList]
    cases hdest : aluDestReg op with
    | none =>
      simp only [List.filterMap_cons, hdest] at hnm
      rw [ih _ hnm, getReg_execAlu1_ne s op r (by simp [hdest])]
    | some rd =>
      simp only [List.filterMap_cons, hdest, List.mem_cons, not_or] at hnm
      rw [ih _ hnm.2, getReg_execAlu1_ne s op r (by rw [hdest]; simp [Ne.symm hnm.1])]

private theorem w6_cps_alu_step {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (op : Instr) (halu : isAluInstr op = true)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base op))
    (s : State) (hpc : s.pc = pcAt idx) :
    Cps whole regions s ((execAlu1 s op).setPC (pcAt (idx + 1))) 1 (aluCycles1 op) := by
  cases op with
  | LUI rd imm => exact w6_step_lui hb rd imm hcode s hpc rfl
  | ADDI rd rs imm => exact w6_step_addi hb rd rs imm hcode s hpc rfl
  | ADD rd rs1 rs2 => exact w6_step_add hb rd rs1 rs2 hcode s hpc rfl
  | SUB rd rs1 rs2 => exact w6_step_sub hb rd rs1 rs2 hcode s hpc rfl
  | MUL rd rs1 rs2 => exact w6_step_mul hb rd rs1 rs2 hcode s hpc rfl
  | MULH rd rs1 rs2 => exact w6_step_mulh hb rd rs1 rs2 hcode s hpc rfl
  | MULHU rd rs1 rs2 => exact w6_step_mulhu hb rd rs1 rs2 hcode s hpc rfl
  | MULHSU rd rs1 rs2 => exact w6_step_mulhsu hb rd rs1 rs2 hcode s hpc rfl
  | DIV rd rs1 rs2 => exact w6_step_div hb rd rs1 rs2 hcode s hpc rfl
  | DIVU rd rs1 rs2 => exact w6_step_divu hb rd rs1 rs2 hcode s hpc rfl
  | REM rd rs1 rs2 => exact w6_step_rem hb rd rs1 rs2 hcode s hpc rfl
  | REMU rd rs1 rs2 => exact w6_step_remu hb rd rs1 rs2 hcode s hpc rfl
  | SLLI rd rs sh => exact w6_step_slli hb rd rs sh hcode s hpc rfl
  | SRLI rd rs sh => exact w6_step_srli hb rd rs sh hcode s hpc rfl
  | SRAI rd rs sh => exact w6_step_srai hb rd rs sh hcode s hpc rfl
  | SLL rd rs1 rs2 => exact w6_step_sll hb rd rs1 rs2 hcode s hpc rfl
  | SRL rd rs1 rs2 => exact w6_step_srl hb rd rs1 rs2 hcode s hpc rfl
  | OR rd rs1 rs2 => exact w6_step_or hb rd rs1 rs2 hcode s hpc rfl
  | AND rd rs1 rs2 => exact w6_step_and hb rd rs1 rs2 hcode s hpc rfl
  | XOR rd rs1 rs2 => exact w6_step_xor hb rd rs1 rs2 hcode s hpc rfl
  | ORI rd rs imm => exact w6_step_ori hb rd rs imm hcode s hpc rfl
  | ANDI rd rs imm => exact w6_step_andi hb rd rs imm hcode s hpc rfl
  | XORI rd rs imm => exact w6_step_xori hb rd rs imm hcode s hpc rfl
  | SLTU rd rs1 rs2 => exact w6_step_sltu hb rd rs1 rs2 hcode s hpc rfl
  | _ => cases halu

/-- Zero-blowup straight-line execution of ANY contiguous ALU slice! -/
theorem w6_cps_alu_slice {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (ops : List Instr) (hb : idx + ops.length < 2 ^ 40)
    (hcode : ∀ j (hj : j < ops.length), (whole.code[idx + j]?).bind decodeInstruction = some (.base ops[j]))
    (halu : ops.all isAluInstr = true)
    (s : State) (hpc : s.pc = pcAt idx) :
    Cps whole regions s ((execAluList s ops).setPC (pcAt (idx + ops.length))) ops.length (aluCycles ops) := by
  induction ops generalizing idx s with
  | nil =>
    have hfin : (execAluList s []).setPC (pcAt (idx + 0)) = s := by
      cases s; simp only [execAluList, Nat.add_zero] at *; simp [MachineState.setPC, hpc]
    simp only [List.length_nil]
    rw [hfin]
    exact fun fuel => by simp [Execution.charge, aluCycles]
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at halu
    have h0_code : (whole.code[idx]?).bind decodeInstruction = some (.base op) := by
      have h := hcode 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have h0 := w6_cps_alu_step (regions := regions) (by simp at hb; omega) op halu.1 h0_code s hpc
    have hrest_code : ∀ j (hj : j < rest.length),
        (whole.code[(idx + 1) + j]?).bind decodeInstruction = some (.base rest[j]) := by
      intro j hj
      have h := hcode (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rwa [show (idx + 1) + j = idx + (j + 1) by omega]
    have hrest := ih (idx := idx + 1) (by simp at hb; omega) hrest_code
      halu.2 ((execAlu1 s op).setPC (pcAt (idx + 1))) rfl
    have hc := h0.trans hrest
    refine cps_finish hc ?_ (by simp; omega) (by simp [aluCycles])
    rw [execAluList_setPC_comm, setPC_overwrite]
    simp only [execAluList, List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]

/-! ## Section 2: Slice Code Fetchers for Every Static Block -/

private theorem slice_getElem {blk : List Instr} {off len j : Nat}
    (hlen : off + len ≤ blk.length) (hj : j < ((blk.drop off).take len).length) :
    ((blk.drop off).take len)[j] = blk[off + j]'(by
      have : ((blk.drop off).take len).length = len := by simp [hlen]; omega
      omega) := by
  simp only [List.getElem_take, List.getElem_drop]

theorem w6_code_slice_of_block (cfg : W6Config) (base off len : Nat) (blk : List Instr)
    (hfetch : ∀ idx k, idx = base + k → (hk : k < blk.length) → ∀ op, blk[k] = op →
      ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op))
    (hlen : off + len ≤ blk.length)
    (ops : List Instr) (hops : (blk.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(base + off) + j]?).bind decodeInstruction = some (.base ops[j]) := by
  subst hops
  intro j hj
  have hlen_eq : ((blk.drop off).take len).length = len := by simp; omega
  have hj_lt : j < len := by omega
  rw [slice_getElem hlen hj]
  exact hfetch ((base + off) + j) (off + j) (by omega) (by omega) _ rfl

theorem w6_code_slice_floatMath (cfg : W6Config) (off len : Nat) (hlen : off + len ≤ blkFloatMath.length)
    (ops : List Instr) (hops : (blkFloatMath.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(3859 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  w6_code_slice_of_block cfg 3859 off len blkFloatMath (w6_code_floatMath_at cfg) hlen ops hops

theorem w6_code_slice_fp128Prep (cfg : W6Config) (off len : Nat) (hlen : off + len ≤ blkFp128Prep.length)
    (ops : List Instr) (hops : (blkFp128Prep.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(4018 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  w6_code_slice_of_block cfg 4018 off len blkFp128Prep (w6_code_fp128Prep_at cfg) hlen ops hops

theorem w6_code_slice_fp128Enum (cfg : W6Config) (off len : Nat) (hlen : off + len ≤ blkFp128Enum.length)
    (ops : List Instr) (hops : (blkFp128Enum.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(4350 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  w6_code_slice_of_block cfg 4350 off len blkFp128Enum (w6_code_fp128Enum_at cfg) hlen ops hops

theorem w6_code_slice_euclid128 (cfg : W6Config) (off len : Nat) (hlen : off + len ≤ blkEuclid128.length)
    (ops : List Instr) (hops : (blkEuclid128.drop off).take len = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(4647 + off) + j]?).bind decodeInstruction = some (.base ops[j]) :=
  w6_code_slice_of_block cfg 4647 off len blkEuclid128 (w6_code_euclid128_at cfg) hlen ops hops

/-! ## Section 3: Multi-Word Arithmetic Definitions & Exact BitVec Lemmas -/

def u128 (hi lo : Word) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

def u192 (w2 w1 w0 : Word) : Nat := w2.toNat * 2 ^ 128 + w1.toNat * 2 ^ 64 + w0.toNat

def s128 (hi lo : Word) : Int := hi.toInt * 2 ^ 64 + (lo.toNat : Int)

def s192 (w2 w1 w0 : Word) : Int := w2.toInt * 2 ^ 128 + (w1.toNat : Int) * 2 ^ 64 + (w0.toNat : Int)

noncomputable def f64Val (m e : Word) : ℝ := (m.toNat : ℝ) * (2 : ℝ) ^ e.toInt

theorem word_slt_zero_iff (w : Word) : BitVec.slt w 0#64 = true ↔ 2 ^ 63 ≤ w.toNat := by
  rw [BitVec.slt_iff_toInt_lt]
  simp only [BitVec.toInt_zero]
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt := w.isLt
  split_ifs with h <;> omega

theorem word_slt_zero_false_iff (w : Word) : BitVec.slt w 0#64 = false ↔ w.toNat < 2 ^ 63 := by
  cases h : BitVec.slt w 0#64
  · simp only [true_iff]
    by_contra hge
    have ht := (word_slt_zero_iff w).mpr (by omega)
    rw [h] at ht; cases ht
  · simp only [Bool.true_eq_false, false_iff]
    have hge := (word_slt_zero_iff w).mp h
    omega

theorem word_shl1_toNat (w : Word) : (w <<< 1).toNat = (2 * w.toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; ring_nf

theorem word_shr1_toNat (w : Word) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem word_shr63_toNat (w : Word) : (w >>> 63).toNat = w.toNat / 2 ^ 63 := by
  rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem word_shl63_toNat (w : Word) : (w <<< 63).toNat = (w.toNat % 2) * 2 ^ 63 := by
  rw [BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have hdiv := Nat.div_add_mod w.toNat 2
  have hlt := Nat.mod_lt w.toNat (by decide : 0 < 2)
  have hmul : w.toNat * 2 ^ 63 = (w.toNat / 2) * 2 ^ 64 + (w.toNat % 2) * 2 ^ 63 := by omega
  rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem word_or_disjoint_toNat {a b : Word} (h : a &&& b = 0#64) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  have h65 : a.setWidth 65 &&& b.setWidth 65 = 0#65 := by
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt; have hb := b.isLt
    have hand : a.toNat &&& b.toNat = 0 := by
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_and] using this
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_zero,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 65), hand]
  have heq := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero (a.setWidth 65) (b.setWidth 65) h65)
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_setWidth] at heq
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 65)] at heq
  rw [BitVec.toNat_or]; exact heq.symm

theorem word_shl1_or_bit_toNat (a b : Word) :
    ((a <<< 1) ||| (b >>> 63)).toNat = (2 * a.toNat) % 2 ^ 64 + b.toNat / 2 ^ 63 := by
  have hand : (a <<< 1) &&& (b >>> 63) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero => simp [BitVec.getLsbD_shiftLeft]
    | succ k =>
      rw [BitVec.getLsbD_ushiftRight]
      have hge : b.getLsbD (63 + (k + 1)) = false := by
        rw [BitVec.getLsbD_eq_getElem?_getD]
        have : 64 ≤ 63 + (k + 1) := by omega
        simp [this]
      rw [hge]; simp
  rw [word_or_disjoint_toNat hand, word_shl1_toNat, word_shr63_toNat]

theorem word_shr1_or_shl63_toNat (a b : Word) :
    ((a >>> 1) ||| (b <<< 63)).toNat = a.toNat / 2 + (b.toNat % 2) * 2 ^ 63 := by
  have hand : (a >>> 1) &&& (b <<< 63) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h63 : i < 63
    · rw [BitVec.getLsbD_shiftLeft]
      simp [show ¬ 63 ≤ i by omega]
    · have hi63 : i = 63 := by omega
      subst hi63
      rw [BitVec.getLsbD_ushiftRight]
      simp
  rw [word_or_disjoint_toNat hand, word_shr1_toNat, word_shl63_toNat]

/-- Exact 192-bit right-shift by 1 (`num >>> 1`). -/
theorem u192_shr1 (w2 w1 w0 : Word) :
    u192 (w2 >>> 1) ((w1 >>> 1) ||| (w2 <<< 63)) ((w0 >>> 1) ||| (w1 <<< 63)) =
      u192 w2 w1 w0 / 2 := by
  unfold u192
  rw [word_shr1_toNat, word_shr1_or_shl63_toNat, word_shr1_or_shl63_toNat]
  have h2 := Nat.div_add_mod w2.toNat 2
  have h1 := Nat.div_add_mod w1.toNat 2
  have h0 := Nat.div_add_mod w0.toNat 2
  have hm0 := Nat.mod_lt w0.toNat (by decide : 0 < 2)
  omega

/-- Exact 192-bit left-shift by 1 with carry-out bit `w2 >>> 63`! -/
theorem u192_shl1 (w2 w1 w0 : Word) :
    (w2 >>> 63).toNat * 2 ^ 192 +
      u192 ((w2 <<< 1) ||| (w1 >>> 63)) ((w1 <<< 1) ||| (w0 >>> 63)) (w0 <<< 1) =
    2 * u192 w2 w1 w0 := by
  unfold u192
  rw [word_shr63_toNat, word_shl1_or_bit_toNat, word_shl1_or_bit_toNat, word_shl1_toNat]
  have h2 : w2.toNat < 2 ^ 64 := w2.isLt
  have h1 : w1.toNat < 2 ^ 64 := w1.isLt
  have h0 : w0.toNat < 2 ^ 64 := w0.isLt
  have d2 := Nat.div_add_mod w2.toNat (2 ^ 63)
  have m2 := Nat.mod_lt w2.toNat (by decide : 0 < 2 ^ 63)
  have d1 := Nat.div_add_mod w1.toNat (2 ^ 63)
  have m1 := Nat.mod_lt w1.toNat (by decide : 0 < 2 ^ 63)
  have d0 := Nat.div_add_mod w0.toNat (2 ^ 63)
  have m0 := Nat.mod_lt w0.toNat (by decide : 0 < 2 ^ 63)
  have p2 : (2 * w2.toNat) % 2 ^ 64 = 2 * (w2.toNat % 2 ^ 63) := by omega
  have p1 : (2 * w1.toNat) % 2 ^ 64 = 2 * (w1.toNat % 2 ^ 63) := by omega
  have p0 : (2 * w0.toNat) % 2 ^ 64 = 2 * (w0.toNat % 2 ^ 63) := by omega
  rw [p2, p1, p0]; omega

/-- Exact 128-bit left-shift by 1 when `hi < 2^63` (or with top bit lost mod `2^128`). -/
theorem u128_shl1_of_lt (hi lo : Word) (hlt : hi.toNat < 2 ^ 63) :
    u128 ((hi <<< 1) ||| (lo >>> 63)) (lo <<< 1) = 2 * u128 hi lo := by
  unfold u128
  rw [word_shl1_or_bit_toNat, word_shl1_toNat]
  have hlo : lo.toNat < 2 ^ 64 := lo.isLt
  have d0 := Nat.div_add_mod lo.toNat (2 ^ 63)
  have m0 := Nat.mod_lt lo.toNat (by decide : 0 < 2 ^ 63)
  have p0 : (2 * lo.toNat) % 2 ^ 64 = 2 * (lo.toNat % 2 ^ 63) := by omega
  have p1 : (2 * hi.toNat) % 2 ^ 64 = 2 * hi.toNat := Nat.mod_eq_of_lt (by omega)
  rw [p0, p1]; omega

/-- Exact 192-bit subtraction with carry-in `c ∈ {0, 1}` when `c * 2^192 + u192 r2 r1 r0 ≥ u192 d2 d1 d0`
and `c * 2^192 + u192 r2 r1 r0 - u192 d2 d1 d0 < 2^192`! -/
theorem u192_sub_exact (c : Nat) (r2 r1 r0 d2 d1 d0 : Word)
    (hc : c ≤ 1)
    (hge : u192 d2 d1 d0 ≤ c * 2 ^ 192 + u192 r2 r1 r0)
    (hlt : c * 2 ^ 192 + u192 r2 r1 r0 - u192 d2 d1 d0 < 2 ^ 192) :
    let b0 : Word := if BitVec.ult r0 d0 then 1#64 else 0#64
    let r0' := r0 - d0
    let b1a : Word := if BitVec.ult r1 d1 then 1#64 else 0#64
    let t1 := r1 - d1
    let b1b : Word := if BitVec.ult t1 b0 then 1#64 else 0#64
    let r1' := t1 - b0
    let b1 := b1a + b1b
    let r2' := (r2 - d2) - b1
    u192 r2' r1' r0' = c * 2 ^ 192 + u192 r2 r1 r0 - u192 d2 d1 d0 := by
  intro b0 r0' b1a t1 b1b r1' b1 r2'
  have hr2 := r2.isLt; have hr1 := r1.isLt; have hr0 := r0.isLt
  have hd2 := d2.isLt; have hd1 := d1.isLt; have hd0 := d0.isLt
  have hsub (x y : Word) : (x - y).toNat = if x.toNat < y.toNat then 2 ^ 64 + x.toNat - y.toNat else x.toNat - y.toNat := by
    have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_sub]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : 2 ^ 64 - y.toNat + x.toNat = 2 ^ 64 + (x.toNat - y.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hb0_eq : b0.toNat = if r0.toNat < d0.toNat then 1 else 0 := by
    by_cases h : r0.toNat < d0.toNat <;> simp [b0, BitVec.ult_iff_toNat_lt, h]
  have hb1a_eq : b1a.toNat = if r1.toNat < d1.toNat then 1 else 0 := by
    by_cases h : r1.toNat < d1.toNat <;> simp [b1a, BitVec.ult_iff_toNat_lt, h]
  have hb1b_eq : b1b.toNat = if t1.toNat < b0.toNat then 1 else 0 := by
    by_cases h : t1.toNat < b0.toNat <;> simp [b1b, BitVec.ult_iff_toNat_lt, h]
  have hlin0 : r0'.toNat + d0.toNat = r0.toNat + b0.toNat * 2 ^ 64 := by
    have hs := hsub r0 d0; dsimp only [r0']
    rw [hs, hb0_eq]; split_ifs <;> omega
  have hlin1a : t1.toNat + d1.toNat = r1.toNat + b1a.toNat * 2 ^ 64 := by
    have hs := hsub r1 d1; dsimp only [t1]
    rw [hs, hb1a_eq]; split_ifs <;> omega
  have hlin1b : r1'.toNat + b0.toNat = t1.toNat + b1b.toNat * 2 ^ 64 := by
    have hs := hsub t1 b0; dsimp only [r1']
    rw [hs, hb1b_eq]; split_ifs <;> omega
  have hb1a_le : b1a.toNat ≤ 1 := by rw [hb1a_eq]; split_ifs <;> omega
  have hb1b_le : b1b.toNat ≤ 1 := by rw [hb1b_eq]; split_ifs <;> omega
  have hb1_eq : b1.toNat = b1a.toNat + b1b.toNat := by
    dsimp only [b1]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hlin1 : r1'.toNat + d1.toNat + b0.toNat = r1.toNat + b1.toNat * 2 ^ 64 := by omega
  have hr2'_lt : r2'.toNat < 2 ^ 64 := r2'.isLt
  have hr1'_lt : r1'.toNat < 2 ^ 64 := r1'.isLt
  have hr0'_lt : r0'.toNat < 2 ^ 64 := r0'.isLt
  have hlin2 : r2'.toNat = c * 2 ^ 64 + r2.toNat - d2.toNat - b1.toNat := by
    unfold u192 at hge hlt
    have hge2 : d2.toNat + b1.toNat ≤ c * 2 ^ 64 + r2.toNat := by omega
    have hlt2 : c * 2 ^ 64 + r2.toNat - d2.toNat - b1.toNat < 2 ^ 64 := by omega
    dsimp only [r2']
    rw [hsub (r2 - d2) b1, hsub r2 d2]
    split_ifs <;> omega
  unfold u192 at hge hlt ⊢
  omega

/-- Exact `BitVec` add-with-carry helper: `a + b` + carry bit `SLTU (a + b) b`. -/
theorem word_add_carry (a b : Word) :
    (a + b).toNat + (if BitVec.ult (a + b) b then 1 else 0) * 2 ^ 64 = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hc_eq : (if BitVec.ult (a + b) b then 1 else 0) = if (a + b).toNat < b.toNat then 1 else 0 := by
    by_cases h : (a + b).toNat < b.toNat <;> simp [BitVec.ult_iff_toNat_lt, h]
  rw [hc_eq]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · have hsum : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
    rw [hsum]; split_ifs <;> omega
  · have hsum : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]; omega
    rw [hsum]; split_ifs <;> omega

/-- Exact `BitVec` add-with-carry helper (`SLTU (a + b) a` symmetric form). -/
theorem word_add_carry_left (a b : Word) :
    (a + b).toNat + (if BitVec.ult (a + b) a then 1 else 0) * 2 ^ 64 = a.toNat + b.toNat := by
  rw [BitVec.add_comm a b, Nat.add_comm a.toNat b.toNat]; exact word_add_carry b a

/-- Exact `rv64_mulhu` value: `(a.toNat * b.toNat) / 2^64`! -/
theorem rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul]
  have ha := a.isLt; have hb := b.isLt
  have hm1 : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hm2 : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have hm3 : a.toNat * b.toNat < 2 ^ 128 := by nlinarith
  rw [hm1, hm2, Nat.mod_eq_of_lt hm3, Nat.shiftRight_eq_div_pow]
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  exact Nat.mod_eq_of_lt hdiv

private theorem signExtend128_toInt (a : Word) : (a.signExtend 128).toInt = a.toInt := by
  rw [BitVec.toInt_signExtend]
  have hmin : min 128 64 = 64 := by decide
  rw [hmin]
  exact Int.bmod_eq_of_le_mul_two (by have := a.le_toInt; omega) (by have := a.toInt_lt; omega)

private theorem signExtend128_toNat_mod64 (a : Word) : (a.signExtend 128).toNat % 2 ^ 64 = a.toNat := by
  have h := signExtend128_toInt a
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
  have ha := a.isLt; have hs := (a.signExtend 128).isLt
  split_ifs at h with h1 h2
  · have : (a.signExtend 128).toNat = a.toNat := by omega
    rw [this, Nat.mod_eq_of_lt ha]
  · omega
  · omega
  · have : (a.signExtend 128).toNat = a.toNat + (2 ^ 64 - 1) * 2 ^ 64 := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- Exact `s128 (rv64_mulh a b) (a * b) = a.toInt * b.toInt`! -/
theorem rv64_mulh_exact (a b : Word) :
    s128 (rv64_mulh a b) (a * b) = a.toInt * b.toInt := by
  unfold s128 rv64_mulh
  set p : BitVec 128 := a.signExtend 128 * b.signExtend 128
  have ha : -((2 : Int) ^ 63) ≤ a.toInt ∧ a.toInt < 2 ^ 63 := ⟨a.le_toInt, a.toInt_lt⟩
  have hb : -((2 : Int) ^ 63) ≤ b.toInt ∧ b.toInt < 2 ^ 63 := ⟨b.le_toInt, b.toInt_lt⟩
  have hp_int : p.toInt = a.toInt * b.toInt := by
    dsimp only [p]
    rw [BitVec.toInt_mul, signExtend128_toInt, signExtend128_toInt]
    exact Int.bmod_eq_of_le_mul_two
      (by push_cast; nlinarith [ha.1, ha.2, hb.1, hb.2])
      (by push_cast; nlinarith [ha.1, ha.2, hb.1, hb.2])
  have hlo : (a * b).toNat = p.toNat % 2 ^ 64 := by
    dsimp only [p]
    rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
    conv_rhs => rw [Nat.mul_mod, signExtend128_toNat_mod64, signExtend128_toNat_mod64]
  have hhi : ((p >>> 64).truncate 64).toInt = p.toInt / 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hplt := p.isLt
    have hq_lt : p.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
    rw [Nat.mod_eq_of_lt hq_lt, BitVec.toInt_eq_toNat_cond]
    have hdm := Nat.div_add_mod p.toNat (2 ^ 64)
    have hmlt := Nat.mod_lt p.toNat (by decide : 0 < 2 ^ 64)
    split_ifs with h1 h2 <;> omega
  have hdm := Int.mul_ediv_add_emod p.toInt (2 ^ 64)
  have hmod : p.toInt % (2 ^ 64 : Int) = (p.toNat % 2 ^ 64 : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hplt := p.isLt
    split_ifs with h <;> omega
  rw [hhi, hlo, ← hp_int]; omega

/-- Exact `s128 (rv64_mulhsu a b) (a * b) = a.toInt * (b.toNat : Int)`! -/
theorem rv64_mulhsu_exact (a b : Word) :
    s128 (rv64_mulhsu a b) (a * b) = a.toInt * (b.toNat : Int) := by
  unfold s128 rv64_mulhsu
  set p : BitVec 128 := a.signExtend 128 * b.zeroExtend 128
  have ha : -((2 : Int) ^ 63) ≤ a.toInt ∧ a.toInt < 2 ^ 63 := ⟨a.le_toInt, a.toInt_lt⟩
  have hb : (0 : Int) ≤ (b.toNat : Int) ∧ (b.toNat : Int) < 2 ^ 64 := ⟨Int.natCast_nonneg _, by exact_mod_cast b.isLt⟩
  have hb_nat : (b.zeroExtend 128).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  have hb_int : (b.zeroExtend 128).toInt = (b.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hb_nat, if_pos (by have := b.isLt; omega)]
  have hp_int : p.toInt = a.toInt * (b.toNat : Int) := by
    dsimp only [p]
    rw [BitVec.toInt_mul, signExtend128_toInt, hb_int]
    exact Int.bmod_eq_of_le_mul_two
      (by push_cast; nlinarith [ha.1, ha.2, hb.1, hb.2])
      (by push_cast; nlinarith [ha.1, ha.2, hb.1, hb.2])
  have hlo : (a * b).toNat = p.toNat % 2 ^ 64 := by
    dsimp only [p]
    rw [BitVec.toNat_mul, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
    conv_rhs => rw [Nat.mul_mod, signExtend128_toNat_mod64, hb_nat, Nat.mod_eq_of_lt b.isLt]
  have hhi : ((p >>> 64).truncate 64).toInt = p.toInt / 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hplt := p.isLt
    have hq_lt : p.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
    rw [Nat.mod_eq_of_lt hq_lt, BitVec.toInt_eq_toNat_cond]
    have hdm := Nat.div_add_mod p.toNat (2 ^ 64)
    have hmlt := Nat.mod_lt p.toNat (by decide : 0 < 2 ^ 64)
    split_ifs with h1 h2 <;> omega
  have hdm := Int.mul_ediv_add_emod p.toInt (2 ^ 64)
  have hmod : p.toInt % (2 ^ 64 : Int) = (p.toNat % 2 ^ 64 : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hplt := p.isLt
    split_ifs with h <;> omega
  rw [hhi, hlo, ← hp_int]; omega

/-- Exact RV64IM signed floor division via `DIV` + `REM` + `if rem < 0 then q - 1 else q`! -/
theorem rv64_floor_div_exact (a : Word) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ 30)
    (ha : |a.toInt| < 2 ^ 60) :
    let rw_ : Word := BitVec.ofNat 64 r
    let q := rv64_div a rw_
    let rem := rv64_rem a rw_
    let qFloor := if BitVec.slt rem 0#64 then q + signExtend12 (BitVec.ofNat 12 4095) else q
    qFloor.toInt = a.toInt / (r : Int) ∧
      (r : Int) * qFloor.toInt ≤ a.toInt ∧ a.toInt < (r : Int) * (qFloor.toInt + 1) := by
  intro rw_ q rem qFloor
  have hr_ne : rw_ ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [rw_, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)] at this; omega
  have hr_int : rw_.toInt = (r : Int) := by
    dsimp only [rw_]; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (by omega)]
  have hq_eq : q = BitVec.sdiv a rw_ := by
    dsimp only [q, rv64_div]; simp [beq_iff_eq, hr_ne]
  have hrem_eq : rem = BitVec.srem a rw_ := by
    dsimp only [rem, rv64_rem]; simp [beq_iff_eq, hr_ne]
  have htd_bd : |a.toInt.tdiv (r : Int)| < 2 ^ 61 ∧
      |a.toInt.tmod (r : Int)| < (r : Int) ∧
      (r : Int) * a.toInt.tdiv (r : Int) + a.toInt.tmod (r : Int) = a.toInt := by
    have ha_b := abs_lt.mp ha
    cases ha_c : a.toInt with
    | ofNat m =>
      rw [ha_c] at ha_b
      have ht : (Int.ofNat m).tdiv (Int.ofNat r) = Int.ofNat (m / r) := rfl
      have hm : (Int.ofNat m).tmod (Int.ofNat r) = Int.ofNat (m % r) := rfl
      have hdm : r * (m / r) + m % r = m := by have := Nat.div_add_mod m r; omega
      have hml := Nat.mod_lt m (by omega : 0 < r)
      have hdl : m / r ≤ m := Nat.div_le_self m r
      rw [show (r : Int) = Int.ofNat r from rfl, ht, hm]
      simp only [Int.ofNat_eq_coe] at ha_b ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_lt]; constructor <;> linarith [Int.natCast_nonneg (m / r), show ((m / r : Nat) : Int) ≤ (m : Int) from by exact_mod_cast hdl]
      · rw [abs_lt]; constructor <;> linarith [Int.natCast_nonneg (m % r), show ((m % r : Nat) : Int) < (r : Int) from by exact_mod_cast hml]
      · exact_mod_cast hdm
    | negSucc m =>
      rw [ha_c] at ha_b
      have ht : (Int.negSucc m).tdiv (Int.ofNat r) = -(Int.ofNat ((m + 1) / r)) := rfl
      have hm : (Int.negSucc m).tmod (Int.ofNat r) = -(Int.ofNat ((m + 1) % r)) := rfl
      have hdm : r * ((m + 1) / r) + (m + 1) % r = m + 1 := by have := Nat.div_add_mod (m + 1) r; omega
      have hml := Nat.mod_lt (m + 1) (by omega : 0 < r)
      have hdl : (m + 1) / r ≤ m + 1 := Nat.div_le_self (m + 1) r
      rw [show (r : Int) = Int.ofNat r from rfl, ht, hm]
      simp only [Int.ofNat_eq_coe, Int.negSucc_eq] at ha_b ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_lt]; constructor <;> linarith [Int.natCast_nonneg ((m + 1) / r), show (((m + 1) / r : Nat) : Int) ≤ (m : Int) + 1 from by exact_mod_cast hdl]
      · rw [abs_lt]; constructor <;> linarith [Int.natCast_nonneg ((m + 1) % r), show (((m + 1) % r : Nat) : Int) < (r : Int) from by exact_mod_cast hml]
      · have hdmI : (r : Int) * (((m + 1) / r : Nat) : Int) + (((m + 1) % r : Nat) : Int) = (m : Int) + 1 := by exact_mod_cast hdm
        linarith
  have hq_int : q.toInt = a.toInt.tdiv (r : Int) := by
    rw [hq_eq, BitVec.toInt_sdiv, hr_int]
    have := abs_lt.mp htd_bd.1
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have hrem_int : rem.toInt = a.toInt.tmod (r : Int) := by
    rw [hrem_eq, BitVec.toInt_srem, hr_int]
  have hm1_eq : (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 := by decide
  have hqf_int : qFloor.toInt = if a.toInt.tmod (r : Int) < 0 then a.toInt.tdiv (r : Int) - 1 else a.toInt.tdiv (r : Int) := by
    dsimp only [qFloor]
    have hcond : (BitVec.slt rem 0#64 = true) ↔ (a.toInt.tmod (r : Int) < 0) := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, hrem_int]
    by_cases h : a.toInt.tmod (r : Int) < 0
    · have ht : BitVec.slt rem 0#64 = true := hcond.mpr h
      rw [if_pos ht, if_pos h, BitVec.toInt_add, hm1_eq, hq_int]
      have := abs_lt.mp htd_bd.1
      rw [Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
    · have hf : BitVec.slt rem 0#64 = false := Bool.eq_false_iff.mpr (fun ht => h (hcond.mp ht))
      rw [if_neg (by rw [hf]; decide), if_neg h, hq_int]
  have hlo : (r : Int) * qFloor.toInt ≤ a.toInt := by
    rw [hqf_int]; have := abs_lt.mp htd_bd.2.1; have := htd_bd.2.2; split_ifs <;> nlinarith
  have hhi : a.toInt < (r : Int) * (qFloor.toInt + 1) := by
    rw [hqf_int]; have := abs_lt.mp htd_bd.2.1; have := htd_bd.2.2; split_ifs <;> nlinarith
  have hed : qFloor.toInt = a.toInt / (r : Int) := by
    have hdm := Int.mul_ediv_add_emod a.toInt (r : Int)
    have hm0 := Int.emod_nonneg a.toInt (by omega : (r : Int) ≠ 0)
    have hml := Int.emod_lt_of_pos a.toInt (by omega : (0 : Int) < (r : Int))
    nlinarith
  exact ⟨hed, hlo, hhi⟩

#print axioms w6_cps_alu_slice
#print axioms u192_sub_exact
#print axioms rv64_mulhu_toNat
#print axioms rv64_mulh_exact
#print axioms rv64_mulhsu_exact
#print axioms rv64_floor_div_exact

end HermiteSVP.W6.AluFast
