import RiscvCandidate.MainReduceMemory
import RiscvCandidate.MainReduceControl
import RiscvCandidate.MainReducePivot
import RiscvCandidate.ReductionCycles
import RiscvCandidate.BRow
import RiscvCandidate.LazyRun

/-! Full basis-row, coefficient-prefix, and pivot updates after quotient selection. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Words of the pending-term list after a reducing column: `APP` appends `(-q, row j)`. -/
def listAfter (start : State) (j R : Nat) (q : Int) (off : Nat) : BitVec 64 :=
  if off = 24 + 16 * R then workSlot (64 + 8 * j)
  else if off = 16 + 16 * R then BitVec.ofInt 64 (-q)
  else if off = 0 then BitVec.ofNat 64 (R + 1)
  else start.getMem (Lazy.listAddr off)

/-! ### Decoding the quotient (1988..1993) -/

def qdecInstructions : List Instr :=
  [.LUI .x7 528, .LD .x9 .x7 16, .LD .x8 .x7 0, .SUB .x8 .x0 .x8, .XOR .x9 .x9 .x8, .SUB .x16 .x9 .x8]
def qdec (state : State) : State := qdecInstructions.foldl execInstrBr state

theorem qdec_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1988)) :
    (qdec state).pc = BitVec.ofNat 64 (4096 + 4 * 1994) ∧
    (qdec state).getReg .x16 = oneWord state (workSlot 272) ∧
    (∀ address, (qdec state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x16 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → (qdec state).getReg reg = state.getReg reg) := by
  simp only [qdec, qdecInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, brow_lui528, ExactDiv.reg_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · rfl
  · first | rfl | trivial
  · intro reg h16 h7 h8 h9; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_qdec (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1988)) :
    Runs Program.image state (qdec state) 6 6 := by
  have h := run_pathPriced qdecInstructions [1988,1989,1990,1991,1992,1993] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [qdecInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · refine load_valid _ _ _ _ 272 16 (by decide) (by decide) (by decide) ?_
        simp only [qdecInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      · refine load_valid _ _ _ _ 272 0 (by decide) (by decide) (by decide) ?_
        simp only [qdecInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, brow_lui528]
        decide
      all_goals rfl)
  exact h

theorem quotient_word (state : State) (q : Int) (qStored : StoresInt state (workSlot 272) q) (qnz : q ≠ 0)
    (qBound : q.natAbs ≤ 2^29) : oneWord state (workSlot 272) = BitVec.ofInt 64 q := by
  obtain ⟨neg, dig, st, val⟩ := qStored
  have short := stores_length_le st 1 (by rw [val]; simp [limbBase]; omega)
  have one : dig.length = 1 := by
    rcases Nat.lt_or_ge dig.length 1 with h | h
    · have e : dig = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst e; exfalso; apply qnz; rw [← val]; simp [signedLimbValue, limbValue]
    · omega
  rw [oneWord_eq state _ (by rw [show signExtend12 (8 : BitVec 12) = (8 : BitVec 64) by decide]; have := st.2.1; rw [one] at this; exact this),
    shortWord_value st short, val]

structure ReduceRowsResult (start finish : State) (k j : Nat) (q d pivot : Int) (R : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  basisSame : ∀ index, index < 64 → SlotMemoryEq start finish (workSlot index)
  pivot : StoresInt finish (coefficientSlot k j) (pivot-q*d)
  registers : RowRegisters start finish
  memory : ColumnMemory start finish k j
  lower : ∀ col, col < j → SlotMemoryEq start finish (workSlot (64 + 8 * k + col))
  list : ∀ off, off < 4096 → finish.getMem (Lazy.listAddr off) = listAfter start j R q off

theorem run_reduceRows (state : State) (k j : Nat) (q d pivot : Int) (R : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*1988))
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (hk : k < 8) (hjk : j < k)
    (qStored : StoresInt state (workSlot 272) q) (qnz : q ≠ 0)
    (pivotStored : StoresInt state (coefficientSlot k j) (pivot-q*d))
    (qBound : q.natAbs ≤ 2^29)
    (hR : R < 8) (mR : state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionRowTailBudget j ∧
      ReduceRowsResult state finish k j q d pivot R := by
  have run1 := run_qdec state pc
  obtain ⟨p1, x16a, m1, g1⟩ := qdec_fields state pc
  set s1 := qdec state
  have run2 := AddSubWide.run_jal s1 1994 (9792 : BitVec 21) p1 (by decide) rfl
  set s2 := execInstrBr s1 (.JAL .x0 (9792 : BitVec 21))
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4442) := by rw [AddSubWide.jal_pc, p1]; decide
  have g2 : ∀ reg, s2.getReg reg = s1.getReg reg := fun reg => AddSubWide.jal_regs _ _ reg
  have m2 : ∀ a, s2.getMem a = state.getMem a := by intro a; rw [AddSubWide.jal_mem, m1]
  obtain ⟨fin, run3, p3, m3, g3⟩ := Lazy.run_append s2 R j (BitVec.ofInt 64 q) hR (by omega) p2
    (by rw [g2, x16a, quotient_word state q qStored qnz qBound])
    (by rw [g2, g1 _ (by decide) (by decide) (by decide) (by decide), rj])
    (by rw [m2, mR])
  have frame : ∀ index, index < 288 → index ≠ 270 → SlotMemoryEq state fin (workSlot index) := by
    intro index hi hne off ho
    have ne : ∀ p, p < 4096 → wordAddress (workSlot index) off ≠ Lazy.listAddr p :=
      fun p hp => slots_ne index 270 off p hi (by decide) ho hp hne
    rw [m3, if_neg (ne _ (by omega)), if_neg (ne _ (by omega)), if_neg (ne 0 (by decide)), m2]
  refine ⟨fin, _, _, (run1.thenDo run2).thenDo run3, by unfold reductionRowTailBudget; omega, p3,
    fun index hi => frame index (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [coefficientSlot_work] at pivotStored ⊢
    exact pivotStored.frame (frame _ (by omega) (by omega))
  · intro reg h _
    obtain ⟨_, _, _, _, a7, a8, a9, _, a11, a12, a13, a14, a15, a16, _, _⟩ := Lazy.kept_ne h
    rw [g3 reg a11 a12 a13 a14 a15, g2, g1 reg a16 a7 a8 a9]
  · intro index inside outside
    exact frame index inside (by rcases outside.1 with h | h <;> omega)
  · intro col hc
    exact frame _ (by omega) (by omega)
  · intro off ho
    rw [m3]
    unfold listAfter
    by_cases h24 : off = 24 + 16 * R
    · rw [h24, if_pos rfl, if_pos rfl]
    · rw [if_neg (Lazy.listAddr_ne _ _ ho (by omega) h24), if_neg h24]
      by_cases h16 : off = 16 + 16 * R
      · rw [h16, if_pos rfl, if_pos rfl, BitVec.ofInt_neg]
      · rw [if_neg (Lazy.listAddr_ne _ _ ho (by omega) h16), if_neg h16]
        by_cases h0 : off = 0
        · rw [h0, if_pos rfl, if_pos rfl]
        · rw [if_neg (Lazy.listAddr_ne _ _ ho (by decide) h0), if_neg h0, m2]

end HermiteSVP.RiscvCandidate.MainExecution
