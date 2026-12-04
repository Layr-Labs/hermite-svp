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

/-- Words of the pending-term list after a column: `APP` appends `(-q, row j)` for `j ≥ 1`. -/
def listAfter (start : State) (j R : Nat) (q : Int) (off : Nat) : BitVec 64 :=
  if j = 0 then start.getMem (Lazy.listAddr off)
  else if off = 24 + 16 * R then workSlot (64 + 8 * j)
  else if off = 16 + 16 * R then BitVec.ofInt 64 (-q)
  else if off = 0 then BitVec.ofNat 64 (R + 1)
  else start.getMem (Lazy.listAddr off)

structure ReduceRowsResult (start finish : State) (n k j : Nat) (q d pivot : Int)
    (bs bt : Nat → Int) (R : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  basis : ∀ col, col < n → finish.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col-q*bs col)
  pivot : StoresInt finish (coefficientSlot k j) (pivot-q*d)
  registers : RowRegisters start finish
  memory : ColumnMemory start finish k j
  lower : ∀ col, col < j → SlotMemoryEq start finish (workSlot (64 + 8 * k + col))
  list : ∀ off, off < 4096 → finish.getMem (Lazy.listAddr off) = listAfter start j R q off

theorem run_reduceRows (state : State) (n k j : Nat) (q d pivot : Int)
    (bs bt : Nat → Int) (R : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*1988))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (hn : 0 < n) (nle : n ≤ 8) (hk : k < n) (hjk : j < k)
    (qStored : StoresInt state (workSlot 272) q) (qnz : q ≠ 0)
    (pivotStored : StoresInt state (coefficientSlot k j) (pivot-q*d))
    (bsStored : ∀ col, col < n → state.getMem (basisSlot j col) = BitVec.ofInt 64 (bs col))
    (btStored : ∀ col, col < n → state.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col))
    (qBound : q.natAbs ≤ 2^29)
    (hR : R < 8) (mR : j ≠ 0 → state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionRowTailBudget j ∧
      ReduceRowsResult state finish n k j q d pivot bs bt R := by
  obtain ⟨basisEnd,basisSteps,basisCycles,basisRun,basisCost,basisResult⟩ :=
    run_reduceBasisRow state k j n q bs bt hn nle (by omega) (by omega) (by omega) pc rk rj rn
      (by simpa only [temporarySlot_work] using qStored) qnz bsStored btStored qBound
  have basisPc : basisEnd.pc = BitVec.ofNat 64 (4096+4*240) := basisResult.pc
  have basisRegs : RowRegisters state basisEnd := basisResult.registers
  have basisMemory : ColumnMemory state basisEnd k j :=
    basisResult.memory.columnMemory nle (by simp)
  have basisOther (index : Nat) (hi : index < 288) (hlo : 64 ≤ index)
      (h3 : index ≠ 259) (h4 : index ≠ 260) :
      SlotMemoryEq state basisEnd (workSlot index) := by
    apply basisResult.memory index hi h3 h4
    intro col hc
    simp only [reduceRowWork,Bool.false_eq_true,ite_false,Nat.zero_add]
    omega
  have x20b : basisEnd.getReg .x20 = BitVec.ofNat 64 j :=
    (basisRegs .x20 (by simp [MainRegister]) (by decide)).trans rj
  have listB : ∀ off, off < 4096 → basisEnd.getMem (Lazy.listAddr off) = state.getMem (Lazy.listAddr off) :=
    fun off ho => basisOther 270 (by decide) (by decide) (by decide) (by decide) off ho
  -- the tail: either the plain exit (j = 0) or the append (j ≥ 1)
  have tail : ∃ finish steps cycles, Runs Program.image basisEnd finish steps cycles ∧
      cycles ≤ (if j = 0 then 2 else 15) ∧ finish.pc = BitVec.ofNat 64 (4096+4*288) ∧
      (∀ reg, SweepKept reg → finish.getReg reg = basisEnd.getReg reg) ∧
      (∀ index, index < 288 → index ≠ 270 → SlotMemoryEq basisEnd finish (workSlot index)) ∧
      (∀ off, off < 4096 → finish.getMem (Lazy.listAddr off) = listAfter state j R q off) := by
    by_cases j0 : j = 0
    · subst j0
      have same : basisEnd.getReg .x20 = basisEnd.getReg .x0 := by rw [x20b]; rfl
      have run1 := run_beq_taken basisEnd 240 .x20 .x0 (BitVec.ofInt 13 80) basisPc (by decide) rfl same
      set s1 := basisEnd.setPC (basisEnd.pc + signExtend13 (BitVec.ofInt 13 80))
      have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 260) := by
        show basisEnd.pc + _ = _; rw [basisPc]; decide
      obtain ⟨tailRun,tailPc,tailRegs,tailMem⟩ :=
        run_rowTail s1 260 (BitVec.ofInt 21 112) 288 (by decide) p1 (by rfl) (by decide)
      refine ⟨_, _, _, run1.thenDo tailRun, by simp, tailPc, fun reg _ => by rw [tailRegs, reg_pc],
        fun index _ _ off _ => by rw [tailMem, mem_pc], fun off ho => ?_⟩
      rw [tailMem, mem_pc, listB off ho]; simp [listAfter]
    · have diff : basisEnd.getReg .x20 ≠ basisEnd.getReg .x0 := by
        have z : basisEnd.getReg .x0 = 0#64 := rfl
        rw [x20b, z]; intro h
        have := congrArg BitVec.toNat h
        simp at this; omega
      have run1 := run_beq_fall basisEnd 240 .x20 .x0 _ basisPc (by decide) rfl diff
      set s1 := basisEnd.setPC (BitVec.ofNat 64 (4096 + 4 * (240 + 1)))
      have run2 := AddSubWide.run_jal s1 241 (16804 : BitVec 21) rfl (by decide) rfl
      set s2 := execInstrBr s1 (.JAL .x0 (16804 : BitVec 21))
      have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4442) := by
        rw [AddSubWide.jal_pc, show s1.pc = BitVec.ofNat 64 (4096 + 4 * (240 + 1)) from rfl]; decide
      have g2 : ∀ reg, s2.getReg reg = basisEnd.getReg reg := by
        intro reg; rw [AddSubWide.jal_regs, reg_pc]
      have m2 : ∀ a, s2.getMem a = basisEnd.getMem a := by intro a; rw [AddSubWide.jal_mem, mem_pc]
      obtain ⟨fin, run3, p3, m3, g3⟩ := Lazy.run_append s2 R j (BitVec.ofInt 64 q) hR (by omega) p2
        (by rw [g2]; exact basisResult.qReg) (by rw [g2, x20b])
        (by rw [m2, ← Lazy.listAddr_zero, listB 0 (by decide), Lazy.listAddr_zero]; exact mR j0)
      refine ⟨fin, _, _, (run1.thenDo run2).thenDo run3, by simp [j0], p3, ?_, ?_, ?_⟩
      · intro reg h
        obtain ⟨_, _, _, _, _, _, _, _, a11, a12, a13, a14, a15, _, _, _⟩ := Lazy.kept_ne h
        rw [g3 reg a11 a12 a13 a14 a15, g2]
      · intro index hi hne off ho
        have ne : ∀ p, p < 4096 → wordAddress (workSlot index) off ≠ Lazy.listAddr p :=
          fun p hp => slots_ne index 270 off p hi (by decide) ho hp hne
        rw [m3, if_neg (ne _ (by omega)), if_neg (ne _ (by omega)), if_neg (ne 0 (by decide)), m2]
      · intro off ho
        rw [m3]
        unfold listAfter
        rw [if_neg j0]
        by_cases h24 : off = 24 + 16 * R
        · rw [h24, if_pos rfl, if_pos rfl]
        · rw [if_neg (Lazy.listAddr_ne _ _ ho (by omega) h24), if_neg h24]
          by_cases h16 : off = 16 + 16 * R
          · rw [h16, if_pos rfl, if_pos rfl, BitVec.ofInt_neg]
          · rw [if_neg (Lazy.listAddr_ne _ _ ho (by omega) h16), if_neg h16]
            by_cases h0 : off = 0
            · rw [h0, if_pos rfl, if_pos rfl]
            · rw [if_neg (Lazy.listAddr_ne _ _ ho (by decide) h0), if_neg h0, m2, listB off ho]
  obtain ⟨finish, tailSteps, tailCycles, tailRun, tailCost, tailPc, tailRegs, tailMem, tailList⟩ := tail
  have pivotStart : StoresInt basisEnd (workSlot (64 + 8 * k + j)) (pivot-q*d) := by
    have := pivotStored.frame (by rw [coefficientSlot_work]; exact basisOther _ (by omega) (by omega) (by omega) (by omega))
    simpa only [coefficientSlot_work] using this
  refine ⟨finish, basisSteps + tailSteps, basisCycles + tailCycles, basisRun.thenDo tailRun, ?_, tailPc,
    ?_, ?_, ?_, ?_, ?_, tailList⟩
  · have nb : 16 + 11 * n ≤ 104 := by omega
    unfold reductionRowTailBudget
    split <;> split at tailCost <;> omega
  · intro col hc
    have first := basisResult.targetStored col hc
    rw [basisSlot_work] at first ⊢
    exact (shadow_of_frame (tailMem _ (by omega) (by omega))).trans first
  · rw [coefficientSlot_work]
    exact pivotStart.frame (tailMem _ (by omega) (by omega))
  · intro reg main ne
    exact (tailRegs reg main).trans (basisRegs reg main ne)
  · intro index inside outside
    have h270 : index ≠ 270 := by rcases outside.1 with h | h <;> omega
    exact (basisMemory index inside outside).trans (tailMem index inside h270)
  · intro col hc
    exact (basisOther _ (by omega) (by omega) (by omega) (by omega)).trans (tailMem _ (by omega) (by omega))

end HermiteSVP.RiscvCandidate.MainExecution
