import Submission.RiscvAsm
import Submission.MathI256
import Submission.Dim4Fetch

/-! Machine-level `GuardedRuns` proofs for `mul256`, `div_u256`, `div_exact_s256`,
and `round_div_s256` in `dim-4`. -/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

/-- Return address rounding helper: even 64-bit PCs are unchanged by `&&& ~~~1`. -/
theorem even_pc_mask {a : Nat} (ha : a < 2 ^ 64) (he : a % 2 = 0) :
    (BitVec.ofNat 64 a) &&& ~~~(1#64) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have hmask : (~~~(1#64)).toNat = 2 ^ 64 - 2 := by decide
  rw [hmask]
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_and, Nat.testBit_zero]; omega
  | succ j =>
    have hlt : a / 2 < 2 ^ 63 := by omega
    have h1 : ((2 ^ 64 - 2) / 2) = 2 ^ 63 - 1 := by norm_num
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, h1]
    by_cases hj : j < 63
    · have : (2 ^ 63 - 1).testBit j = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
      rw [this, Bool.and_true]
    · have h0 : (a / 2).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h0]

/-- `B64`-scaled modular step lemma for `mul256`'s `i + j = 1` terms. -/
theorem acc1_mod (t1 t2 t3 x y : Limb) :
    let lo := x * y
    let hi := rv64_mulhu x y
    let t1' := t1 + lo
    let c1 := if BitVec.ult t1' lo then 1#64 else 0#64
    let hi' := hi + c1
    let t2' := t2 + hi'
    let c2 := if BitVec.ult t2' hi' then 1#64 else 0#64
    let t3' := t3 + c2
    (t1'.toNat + B64 * t2'.toNat + B64 ^ 2 * t3'.toNat) % B64 ^ 3 =
      (t1.toNat + B64 * t2.toNat + B64 ^ 2 * t3.toNat + x.toNat * y.toNat) % B64 ^ 3 := by
  intro lo hi t1' c1 hi' t2' c2 t3'
  have hmul := mul_mulhu_eq x y
  have h1 := limb_add_carry t1 lo
  have h2 := limb_add_carry t2 hi'
  have hhi_lt : hi.toNat ≤ B64 - 2 := by
    have hx := x.isLt; have hy := y.isLt; have hlo := lo.isLt
    unfold B64 at hmul ⊢
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul' : lo.toNat + hi.toNat * 2 ^ 64 = x.toNat * y.toNat := by linarith
    by_contra hgt; push Not at hgt
    have : (2 ^ 64 - 1) * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    norm_num at hxy this hmul'; omega
  have hc1_val : c1.toNat = if BitVec.ult t1' lo then 1 else 0 := by
    dsimp [c1]; split_ifs <;> decide
  have hc2_val : c2.toNat = if BitVec.ult t2' hi' then 1 else 0 := by
    dsimp [c2]; split_ifs <;> decide
  have hhi'_val : hi'.toNat = hi.toNat + c1.toNat := by
    have : c1.toNat ≤ 1 := by rw [hc1_val]; split_ifs <;> omega
    change (hi.toNat + c1.toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by unfold B64 at hhi_lt; omega)
  have ht3'_val : t3'.toNat = (t3.toNat + c2.toNat) % B64 := BitVec.toNat_add t3 c2
  have hcomb : t1'.toNat + B64 * t2'.toNat + B64 ^ 2 * (t3.toNat + c2.toNat) =
      t1.toNat + B64 * t2.toNat + B64 ^ 2 * t3.toNat + x.toNat * y.toNat := by
    have h1' : t1'.toNat + B64 * c1.toNat = t1.toNat + lo.toNat := by rwa [hc1_val]
    have h2' : t2'.toNat + B64 * c2.toNat = t2.toNat + hi'.toNat := by rwa [hc2_val]
    have hcomb_z : (t1'.toNat : Int) + B64 * t2'.toNat + B64 ^ 2 * (t3.toNat + c2.toNat) =
        t1.toNat + B64 * t2.toNat + B64 ^ 2 * t3.toNat + x.toNat * y.toNat := by
      zify at hmul h1' h2' hhi'_val ⊢
      linear_combination h1' + (B64 : Int) * h2' + (B64 : Int) * hhi'_val + hmul
    exact_mod_cast hcomb_z
  rw [ht3'_val]
  have hmod : (t1'.toNat + B64 * t2'.toNat + B64 ^ 2 * ((t3.toNat + c2.toNat) % B64)) % B64 ^ 3 =
      (t1'.toNat + B64 * t2'.toNat + B64 ^ 2 * (t3.toNat + c2.toNat)) % B64 ^ 3 := by
    have hB : 0 < B64 := by unfold B64; positivity
    have : B64 ^ 3 = B64 ^ 2 * B64 := by ring
    rw [this, Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left, ← Nat.add_mod]
  rw [hmod, hcomb]

/-- `B64^2`-scaled modular step lemma for `mul256`'s `i + j = 2` terms. -/
theorem acc2_mod (t2 t3 x y : Limb) :
    let lo := x * y
    let hi := rv64_mulhu x y
    let t2' := t2 + lo
    let c1 := if BitVec.ult t2' lo then 1#64 else 0#64
    let hi' := hi + c1
    let t3' := t3 + hi'
    (t2'.toNat + B64 * t3'.toNat) % B64 ^ 2 =
      (t2.toNat + B64 * t3.toNat + x.toNat * y.toNat) % B64 ^ 2 := by
  intro lo hi t2' c1 hi' t3'
  have hmul := mul_mulhu_eq x y
  have h1 := limb_add_carry t2 lo
  have hhi_lt : hi.toNat ≤ B64 - 2 := by
    have hx := x.isLt; have hy := y.isLt; have hlo := lo.isLt
    unfold B64 at hmul ⊢
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul' : lo.toNat + hi.toNat * 2 ^ 64 = x.toNat * y.toNat := by linarith
    by_contra hgt; push Not at hgt
    have : (2 ^ 64 - 1) * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    norm_num at hxy this hmul'; omega
  have hc1_val : c1.toNat = if BitVec.ult t2' lo then 1 else 0 := by
    dsimp [c1]; split_ifs <;> decide
  have hhi'_val : hi'.toNat = hi.toNat + c1.toNat := by
    have : c1.toNat ≤ 1 := by rw [hc1_val]; split_ifs <;> omega
    change (hi.toNat + c1.toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by unfold B64 at hhi_lt; omega)
  have ht3'_val : t3'.toNat = (t3.toNat + hi'.toNat) % B64 := BitVec.toNat_add t3 hi'
  have hcomb : t2'.toNat + B64 * (t3.toNat + hi'.toNat) =
      t2.toNat + B64 * t3.toNat + x.toNat * y.toNat := by
    have h1' : t2'.toNat + B64 * c1.toNat = t2.toNat + lo.toNat := by rwa [hc1_val]
    nlinarith [hmul, h1', hhi'_val]
  rw [ht3'_val]
  have hmod : (t2'.toNat + B64 * ((t3.toNat + hi'.toNat) % B64)) % B64 ^ 2 =
      (t2'.toNat + B64 * (t3.toNat + hi'.toNat)) % B64 ^ 2 := by
    rw [sq, Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left, ← Nat.add_mod]
  rw [hmod, hcomb]

/-- One pure step helper specialized to `execInstrBr` register updates. -/
theorem getReg_setReg_ne' (s : State) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    (s.setReg r v).getReg r' = s.getReg r' := by
  cases r <;> simp [MachineState.setReg, MachineState.getReg, h]

theorem pure_step_exec {regions : MemoryRegions} {s : State} {idx : Nat} {instr : Instr}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hnomem : memAccess s instr = none := by rfl)
    (hnotbad : ¬∃ c r, instr = .CSRS c r := by simp)
    (hnotctrl : instr ≠ .ECALL ∧ instr ≠ .EBREAK := by simp)
    (hnotpseudo : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP := by simp) :
    GuardedRuns regions image s (execInstrBr s instr) 1 (instructionCycles (.base instr)) :=
  GuardedRuns.step_pure hidx hpc hdec hnomem hnotbad hnotctrl hnotpseudo

/-- **`acc1` block (`8` instructions: `MUL t4,x,y; MULHU t5,x,y; ADD t1,t1,t4; SLTU t6,t1,t4; ADD t5,t5,t6; ADD t2,t2,t5; SLTU t6,t2,t5; ADD t3,t3,t6`)** -/
theorem run_acc1 {regions : MemoryRegions} {s : State} {idx : Nat} {rx ry : Reg}
    (hidx : idx + 8 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hrx : rx ≠ .x5 ∧ rx ≠ .x6 ∧ rx ≠ .x7 ∧ rx ≠ .x28 ∧ rx ≠ .x29 ∧ rx ≠ .x30 ∧ rx ≠ .x31)
    (hry : ry ≠ .x5 ∧ ry ≠ .x6 ∧ ry ≠ .x7 ∧ ry ≠ .x28 ∧ ry ≠ .x29 ∧ ry ≠ .x30 ∧ ry ≠ .x31)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL .x29 rx ry)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.MULHU .x30 rx ry)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x29)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.SLTU .x31 .x6 .x29)))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x31)))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x30)))
    (d6 : (image.code[idx+6]?).bind decodeInstruction = some (.base (.SLTU .x31 .x7 .x30)))
    (d7 : (image.code[idx+7]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x31))) :
    let x := s.getReg rx; let y := s.getReg ry
    let t1 := s.getReg .x6; let t2 := s.getReg .x7; let t3 := s.getReg .x28
    let lo := x * y; let hi := rv64_mulhu x y
    let t1' := t1 + lo; let c1 := if BitVec.ult t1' lo then 1#64 else 0#64
    let hi' := hi + c1; let t2' := t2 + hi'
    let c2 := if BitVec.ult t2' hi' then 1#64 else 0#64
    let t3' := t3 + c2
    ∃ s', GuardedRuns regions image s s' 8 10 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 8)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x5 = s.getReg .x5 ∧
      s'.getReg .x6 = t1' ∧ s'.getReg .x7 = t2' ∧ s'.getReg .x28 = t3' ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s'.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.MUL .x29 rx ry)
  let s2 := execInstrBr s1 (.MULHU .x30 rx ry)
  let s3 := execInstrBr s2 (.ADD .x6 .x6 .x29)
  let s4 := execInstrBr s3 (.SLTU .x31 .x6 .x29)
  let s5 := execInstrBr s4 (.ADD .x30 .x30 .x31)
  let s6 := execInstrBr s5 (.ADD .x7 .x7 .x30)
  let s7 := execInstrBr s6 (.SLTU .x31 .x7 .x30)
  let s8 := execInstrBr s7 (.ADD .x28 .x28 .x31)
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := pc_adv s idx hpc
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) := pc_adv s1 (idx + 1) p1
  have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) := pc_adv s2 (idx + 2) p2
  have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) := pc_adv s3 (idx + 3) p3
  have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 5)) := pc_adv s4 (idx + 4) p4
  have p6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 6)) := pc_adv s5 (idx + 5) p5
  have p7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 7)) := pc_adv s6 (idx + 6) p6
  have p8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 8)) := pc_adv s7 (idx + 7) p7
  have r0 := pure_step_exec (regions := regions) (by omega) hpc d0
  have r1 := pure_step_exec (regions := regions) (by omega) p1 d1
  have r2 := pure_step_exec (regions := regions) (by omega) p2 d2
  have r3 := pure_step_exec (regions := regions) (by omega) p3 d3
  have r4 := pure_step_exec (regions := regions) (by omega) p4 d4
  have r5 := pure_step_exec (regions := regions) (by omega) p5 d5
  have r6 := pure_step_exec (regions := regions) (by omega) p6 d6
  have r7 := pure_step_exec (regions := regions) (by omega) p7 d7
  have hall := ((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  refine ⟨s8, (by
      rw [show (8 : Nat) = 1+1+1+1+1+1+1+1 from rfl, show (10 : Nat) =
        instructionCycles (.base (.MUL .x29 rx ry)) + instructionCycles (.base (.MULHU .x30 rx ry)) +
        instructionCycles (.base (.ADD .x6 .x6 .x29)) + instructionCycles (.base (.SLTU .x31 .x6 .x29)) +
        instructionCycles (.base (.ADD .x30 .x30 .x31)) + instructionCycles (.base (.ADD .x7 .x7 .x30)) +
        instructionCycles (.base (.SLTU .x31 .x7 .x30)) + instructionCycles (.base (.ADD .x28 .x28 .x31)) from rfl]
      exact hall), p8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · simp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC]
    simp [hrx.2.1, hry.2.1, hrx.2.2.1, hry.2.2.1, hrx.2.2.2.1, hry.2.2.2.1,
      hrx.2.2.2.2.1, hry.2.2.2.2.1, hrx.2.2.2.2.2.1, hry.2.2.2.2.2.1, hrx.2.2.2.2.2.2, hry.2.2.2.2.2.2]
    rfl
  · simp only [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC]
    simp [hrx.2.1, hry.2.1, hrx.2.2.1, hry.2.2.1, hrx.2.2.2.1, hry.2.2.2.1,
      hrx.2.2.2.2.1, hry.2.2.2.2.1, hrx.2.2.2.2.2.1, hry.2.2.2.2.2.1, hrx.2.2.2.2.2.2, hry.2.2.2.2.2.2]
    rfl
  · intro r h6 h7 h28 h29 h30 h31
    simp [s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, h6, h7, h28, h29, h30, h31]

/-- **`acc2` block (`6` instructions)** -/
theorem run_acc2 {regions : MemoryRegions} {s : State} {idx : Nat} {rx ry : Reg}
    (hidx : idx + 6 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hrx : rx ≠ .x5 ∧ rx ≠ .x6 ∧ rx ≠ .x7 ∧ rx ≠ .x28 ∧ rx ≠ .x29 ∧ rx ≠ .x30 ∧ rx ≠ .x31)
    (hry : ry ≠ .x5 ∧ ry ≠ .x6 ∧ ry ≠ .x7 ∧ ry ≠ .x28 ∧ ry ≠ .x29 ∧ ry ≠ .x30 ∧ ry ≠ .x31)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL .x29 rx ry)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.MULHU .x30 rx ry)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.SLTU .x31 .x7 .x29)))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x31)))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x30))) :
    let x := s.getReg rx; let y := s.getReg ry
    let t2 := s.getReg .x7; let t3 := s.getReg .x28
    let lo := x * y; let hi := rv64_mulhu x y
    let t2' := t2 + lo; let c1 := if BitVec.ult t2' lo then 1#64 else 0#64
    let hi' := hi + c1; let t3' := t3 + hi'
    ∃ s', GuardedRuns regions image s s' 6 8 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 6)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x5 = s.getReg .x5 ∧ s'.getReg .x6 = s.getReg .x6 ∧
      s'.getReg .x7 = t2' ∧ s'.getReg .x28 = t3' ∧
      (∀ r : Reg, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s'.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.MUL .x29 rx ry)
  let s2 := execInstrBr s1 (.MULHU .x30 rx ry)
  let s3 := execInstrBr s2 (.ADD .x7 .x7 .x29)
  let s4 := execInstrBr s3 (.SLTU .x31 .x7 .x29)
  let s5 := execInstrBr s4 (.ADD .x30 .x30 .x31)
  let s6 := execInstrBr s5 (.ADD .x28 .x28 .x30)
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  have p1 := pc_adv s idx hpc
  have p2 := pc_adv s1 (idx + 1) p1
  have p3 := pc_adv s2 (idx + 2) p2
  have p4 := pc_adv s3 (idx + 3) p3
  have p5 := pc_adv s4 (idx + 4) p4
  have p6 := pc_adv s5 (idx + 5) p5
  have hall := ((((pure_step_exec (regions := regions) (by omega) hpc d0).thenDo
    (pure_step_exec (regions := regions) (by omega) p1 d1)).thenDo
    (pure_step_exec (regions := regions) (by omega) p2 d2)).thenDo
    (pure_step_exec (regions := regions) (by omega) p3 d3)).thenDo
    (pure_step_exec (regions := regions) (by omega) p4 d4) |>.thenDo
    (pure_step_exec (regions := regions) (by omega) p5 d5)
  refine ⟨s6, (by
      rw [show (6 : Nat) = 1+1+1+1+1+1 from rfl, show (8 : Nat) =
        instructionCycles (.base (.MUL .x29 rx ry)) + instructionCycles (.base (.MULHU .x30 rx ry)) +
        instructionCycles (.base (.ADD .x7 .x7 .x29)) + instructionCycles (.base (.SLTU .x31 .x7 .x29)) +
        instructionCycles (.base (.ADD .x30 .x30 .x31)) + instructionCycles (.base (.ADD .x28 .x28 .x30)) from rfl]
      exact hall), p6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
  · simp [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · simp [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · simp only [s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC]
    simp [hrx.2.2.1, hry.2.2.1, hrx.2.2.2.1, hry.2.2.2.1,
      hrx.2.2.2.2.1, hry.2.2.2.2.1, hrx.2.2.2.2.2.1, hry.2.2.2.2.2.1, hrx.2.2.2.2.2.2, hry.2.2.2.2.2.2]
  · simp only [s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC]
    simp [hrx.2.2.1, hry.2.2.1, hrx.2.2.2.1, hry.2.2.2.1,
      hrx.2.2.2.2.1, hry.2.2.2.2.1, hrx.2.2.2.2.2.1, hry.2.2.2.2.2.1, hrx.2.2.2.2.2.2, hry.2.2.2.2.2.2]
    rfl
  · intro r h7 h28 h29 h30 h31
    simp [s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, h7, h28, h29, h30, h31]

/-- **`acc3` block (`2` instructions)** -/
theorem run_acc3 {regions : MemoryRegions} {s : State} {idx : Nat} {rx ry : Reg}
    (hidx : idx + 2 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL .x29 rx ry)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)))
    (hrx : rx ≠ .x29) (hry : ry ≠ .x29) :
    ∃ s', GuardedRuns regions image s s' 2 3 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x28 = s.getReg .x28 + s.getReg rx * s.getReg ry ∧
      (∀ r : Reg, r ≠ .x28 → r ≠ .x29 → s'.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.MUL .x29 rx ry)
  let s2 := execInstrBr s1 (.ADD .x28 .x28 .x29)
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  have p1 := pc_adv s idx hpc
  have p2 := pc_adv s1 (idx + 1) p1
  have hall := (pure_step_exec (regions := regions) (by omega) hpc d0).thenDo
    (pure_step_exec (regions := regions) (by omega) p1 d1)
  refine ⟨s2, (by
      rw [show (2 : Nat) = 1 + 1 from rfl, show (3 : Nat) =
        instructionCycles (.base (.MUL .x29 rx ry)) + instructionCycles (.base (.ADD .x28 .x28 .x29)) from rfl]
      exact hall), p2, ?_, ?_, ?_⟩
  · simp [s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
  · simp [s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, hrx, hry]
  · intro r h28 h29
    simp [s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h28, h29]


end HermiteSVP.Dim4
