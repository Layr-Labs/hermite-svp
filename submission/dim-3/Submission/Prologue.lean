import Submission.Tail

/-!
# The prologue (indices 0–5)

Six instructions turn the ABI entry state into the scan invariant: the base of
the matrix, the constant three for the base-3 decode, the word stride, the row
stride `8k`, and a zeroed counter.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

/-- The basis as a plain function of two naturals. -/
def basisM {k : Nat} (basis : Basis k) : Nat → Nat → Int :=
  fun m c => if h : m < k ∧ c < k then basis ⟨m, h.1⟩ ⟨c, h.2⟩ else 0

theorem basisM_eq {k : Nat} (basis : Basis k) {m c : Nat} (hm : m < k) (hc : c < k) :
    basisM basis m c = basis ⟨m, hm⟩ ⟨c, hc⟩ := by
  simp only [basisM, dif_pos (⟨hm, hc⟩ : m < k ∧ c < k)]

theorem initial_mem {p k S : Nat} {basis : Basis k} (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (m c : Nat) (hm : m < k) (hc : c < k) :
    (riscvDimensionInitial p image basis S gNum gDen).getMem (word (entryAddr k m c))
      = val (basisM basis m c) := by
  have hil : inputLimbs p = 1 := by interval_cases p <;> decide
  have hlt := entryAddr_lt k m c hk hm hc
  have hmk : m * k + c < k * k := by
    calc m * k + c < (m + 1) * k := by rw [Nat.succ_mul]; omega
      _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
  have haddr : (word (entryAddr k m c) : BitVec 64).toNat = entryAddr k m c :=
    toNat_word hlt
  have hin : DIMENSION_INPUT_BASE ≤ entryAddr k m c ∧
      entryAddr k m c < riscvDimensionOutputBase p k := by
    simp only [entryAddr, ebase, riscvDimensionOutputBase, inputBytes, hil]
    omega
  have hdiv : (entryAddr k m c - DIMENSION_INPUT_BASE) / 8 = (m * k + c) + 1 := by
    simp only [entryAddr, ebase]
    omega
  show (if DIMENSION_INPUT_BASE ≤ (word (entryAddr k m c) : BitVec 64).toNat ∧
        (word (entryAddr k m c) : BitVec 64).toNat < riscvDimensionOutputBase p k then
      dimensionInputWord p basis
        (((word (entryAddr k m c) : BitVec 64).toNat - DIMENSION_INPUT_BASE) / 8)
    else _) = _
  rw [haddr, if_pos hin, hdiv]
  show dimensionInputWord p basis ((m * k + c) + 1) = _
  have hentry : (m * k + c) / inputLimbs p = m * k + c := by rw [hil]; omega
  have hrow : (m * k + c) / k = m := by
    rw [Nat.mul_comm m k, Nat.mul_add_div hk0, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hcol : (m * k + c) % k = c := by
    rw [Nat.mul_comm m k, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hc
  show (if h : ((m * k + c) / inputLimbs p) / k < k ∧ ((m * k + c) / inputLimbs p) % k < k then
      signedLimb (basis ⟨_, h.1⟩ ⟨_, h.2⟩) ((m * k + c) % inputLimbs p) else 0) = _
  rw [dif_pos (by rw [hentry, hrow, hcol]; exact ⟨hm, hc⟩)]
  rw [basisM_eq basis hm hc]
  have : (m * k + c) % inputLimbs p = 0 := by rw [hil]; omega
  rw [this]
  show (BitVec.ofInt 64 _ : BitVec 64) = _
  congr 2 <;> simp only [hentry, hrow, hcol]

theorem initial_pc {p k S : Nat} {basis : Basis k} :
    (riscvDimensionInitial p image basis S gNum gDen).pc = word 4096 := by
  show (riscvDimensionInitial p image basis S gNum gDen).pc = word 4096
  simp only [riscvDimensionInitial, MachineState.pc_setReg]
  decide

theorem initial_x10 {p k S : Nat} {basis : Basis k} :
    (riscvDimensionInitial p image basis S gNum gDen).getReg .x10
      = word DIMENSION_INPUT_BASE := by
  show (riscvDimensionInitial p image basis S gNum gDen).getReg .x10 = _
  simp [riscvDimensionInitial, MachineState.getReg, MachineState.setReg]

theorem initial_x11 {p k S : Nat} {basis : Basis k} :
    (riscvDimensionInitial p image basis S gNum gDen).getReg .x11
      = word (riscvDimensionOutputBase p k) := by
  show (riscvDimensionInitial p image basis S gNum gDen).getReg .x11 = _
  simp [riscvDimensionInitial, MachineState.getReg, MachineState.setReg,
    dimensionRegions]

theorem initial_x12 {p k S : Nat} {basis : Basis k} :
    (riscvDimensionInitial p image basis S gNum gDen).getReg .x12 = word k := by
  show (riscvDimensionInitial p image basis S gNum gDen).getReg .x12 = _
  simp [riscvDimensionInitial, MachineState.getReg, MachineState.setReg]

/-- Indices 0–5: the ABI entry state becomes the scan invariant. -/
theorem prologue {p k S : Nat} {basis : Basis k} {regions : MemoryRegions}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S gNum gDen) :
    ∃ f : State,
      RunsWithin regions image (riscvDimensionInitial p image basis S gNum gDen) f 6 7 ∧
      AtScan 27 k (riscvDimensionOutputBase p k) (basisM basis) 0 f := by
  set st : State := riscvDimensionInitial p image basis S gNum gDen with hst
  set a1 : State := execInstrBr st (.ADDI .x6 .x10 8) with ha1
  set a2 : State := execInstrBr a1 (.ADDI .x28 .x0 3) with ha2
  set a3 : State := execInstrBr a2 (.ADDI .x9 .x0 8) with ha3
  set a4 : State := execInstrBr a3 (.MUL .x7 .x12 .x9) with ha4
  set a5 : State := execInstrBr a4 (.ADDI .x26 .x0 0) with ha5
  have c1 : WroteReg st a1 .x6 (st.getReg .x10 + signExtend12 8) := ha1
  have c2 : WroteReg a1 a2 .x28 (a1.getReg .x0 + signExtend12 3) := ha2
  have c3 : WroteReg a2 a3 .x9 (a2.getReg .x0 + signExtend12 8) := ha3
  have c4 : WroteReg a3 a4 .x7 (a3.getReg .x12 * a3.getReg .x9) := ha4
  have c5 : WroteReg a4 a5 .x26 (a4.getReg .x0 + signExtend12 0) := ha5
  have hpc0 : st.pc = word (4096 + 4 * 0) := by rw [hst, initial_pc]
  have o1 : a1.pc = word (4096 + 4 * 1) := by rw [c1.pc, hpc0]; rfl
  have o2 : a2.pc = word (4096 + 4 * 2) := by rw [c2.pc, o1]; rfl
  have o3 : a3.pc = word (4096 + 4 * 3) := by rw [c3.pc, o2]; rfl
  have o4 : a4.pc = word (4096 + 4 * 4) := by rw [c4.pc, o3]; rfl
  have o5 : a5.pc = word (4096 + 4 * 5) := by rw [c5.pc, o4]; rfl
  have hjal : execInstrBr a5 (.JAL .x0 88) = a5.setPC (a5.pc + signExtend21 88) := rfl
  have o6 : (execInstrBr a5 (.JAL .x0 88)).pc = word (4096 + 4 * 27) := by
    rw [hjal]; show a5.pc + signExtend21 88 = _; rw [o5]; rfl
  have v9 : a3.getReg .x9 = val (8 : Int) := by
    rw [c3.eq (by decide), show a2.getReg .x0 = 0 from rfl]; decide
  have v12 : a3.getReg .x12 = word k := by
    rw [c3.ne (by decide), c2.ne (by decide), c1.ne (by decide), hst, initial_x12]
  refine ⟨execInstrBr a5 (.JAL .x0 88), ?_, ?_⟩
  · have t1 : GuardedRuns regions image st a1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 0 (.base (.ADDI .x6 .x10 8))
        (by decide) hpc0 rfl) rfl rfl
    have t2 : GuardedRuns regions image a1 a2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a1 1 (.base (.ADDI .x28 .x0 3))
        (by decide) o1 rfl) rfl rfl
    have t3 : GuardedRuns regions image a2 a3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a2 2 (.base (.ADDI .x9 .x0 8))
        (by decide) o2 rfl) rfl rfl
    have t4 : GuardedRuns regions image a3 a4 1 2 :=
      GuardedRuns.ordinary (fetch_of_code image a3 3 (.base (.MUL .x7 .x12 .x9))
        (by decide) o3 rfl) rfl rfl
    have t5 : GuardedRuns regions image a4 a5 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a4 4 (.base (.ADDI .x26 .x0 0))
        (by decide) o4 rfl) rfl rfl
    have t6 : GuardedRuns regions image a5 (execInstrBr a5 (.JAL .x0 88)) 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a5 5 (.base (.JAL .x0 88))
        (by decide) o5 rfl) rfl rfl
    exact RunsWithin.of (t1.thenDo (t2.thenDo (t3.thenDo (t4.thenDo (t5.thenDo t6)))))
      (by omega) (by omega)
  · refine
      { pc := o6
        r6 := ?_, r7 := ?_, r9 := ?_, r11 := ?_, r12 := ?_, r26 := ?_, r28 := ?_
        hz := by omega
        mem := ?_ }
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
        c1.eq (by decide), hst, initial_x10, word_plus_eight]
      rfl
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.ne (by decide), c4.eq (by decide), v9, v12, mul_eight]
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.ne (by decide), c4.ne (by decide), v9]
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
        c1.ne (by decide), hst, initial_x11]
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.ne (by decide), c4.ne (by decide), v12, word_eq_val]
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.eq (by decide), show a4.getReg .x0 = 0 from rfl]
      decide
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.eq (by decide),
        show a1.getReg .x0 = 0 from rfl]
      decide
    · intro m c hm hc
      rw [hjal]
      simp only [MachineState.getMem_setPC]
      rw [c5.mem, c4.mem, c3.mem, c2.mem, c1.mem, hst,
        initial_mem hp hk0 hk m c hm hc]

end HermiteSVP.Greedy
