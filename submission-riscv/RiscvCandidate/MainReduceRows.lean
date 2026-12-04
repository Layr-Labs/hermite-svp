import RiscvCandidate.MainReduceMemory
import RiscvCandidate.MainReduceControl
import RiscvCandidate.MainReducePivot
import RiscvCandidate.ReductionCycles
import RiscvCandidate.BRow

/-! Full basis-row, coefficient-prefix, and pivot updates after quotient selection. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure ReduceRowsResult (start finish : State) (n k j : Nat) (q d pivot : Int)
    (bs bt cs ct : Nat → Int) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  basis : ∀ col, col < n → finish.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col-q*bs col)
  coefficients : ∀ col, col < j → StoresInt finish (coefficientSlot k col) (ct col-q*cs col)
  pivot : StoresInt finish (coefficientSlot k j) (pivot-q*d)
  registers : RowRegisters start finish
  memory : ColumnMemory start finish k j

theorem run_reduceRows (state : State) (n k j : Nat) (q d pivot : Int)
    (bs bt cs ct : Nat → Int)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*1988))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (hn : 0 < n) (nle : n ≤ 8) (hk : k < n) (hjk : j < k)
    (qStored : StoresInt state (workSlot 272) q) (qnz : q ≠ 0)
    (pivotStored : StoresInt state (coefficientSlot k j) (pivot-q*d))
    (bsStored : ∀ col, col < n → state.getMem (basisSlot j col) = BitVec.ofInt 64 (bs col))
    (btStored : ∀ col, col < n → state.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col))
    (csStored : ∀ col, col < j → StoresInt state (coefficientSlot j col) (cs col))
    (ctStored : ∀ col, col < j → StoresInt state (coefficientSlot k col) (ct col))
    (qBound : q.natAbs ≤ 2^29)
    (csBound : ∀ col, col < j → (cs col).natAbs ≤ 2^(35*col+34))
    (ctBound : ∀ col, col < j → (ct col).natAbs ≤ 2^(35*col+62)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionRowTailBudget j ∧
      ReduceRowsResult state finish n k j q d pivot bs bt cs ct := by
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
  let coeffStart := coefficientHead basisEnd
  have headPc := coefficientHead_fields basisEnd j basisPc
    ((basisRegs .x20 (by simp [MainRegister]) (by decide)).trans rj) (by omega)
  have headFrame (address : BitVec 64) : SlotMemoryEq basisEnd coeffStart address :=
    fun _ _ => headPc.2.2.2 _
  have headRegs : RowRegisters state coeffStart := fun reg h ne =>
    (headPc.2.2.1 reg ne).trans (basisRegs reg h ne)
  have headMemory : ColumnMemory state coeffStart k j :=
    basisMemory.trans (ColumnMemory.of_memory k j headPc.2.2.2)
  have coeffOther (index : Nat) (hi : index < 288) (hlo : 64 ≤ index)
      (h3 : index ≠ 259) (h4 : index ≠ 260) :
      SlotMemoryEq state coeffStart (workSlot index) :=
    (basisOther index hi hlo h3 h4).trans (headFrame _)
  have coeffQ : StoresInt coeffStart (temporarySlot 16) q := by
    simpa only [temporarySlot_work] using qStored.frame (coeffOther 272 (by decide) (by decide) (by decide) (by decide))
  have coeffSource : ∀ col, col < j → StoresInt coeffStart (reduceRowSlot true j col) (cs col) := by
    intro col hc
    have stored : StoresInt state (workSlot (64+8*j+col)) (cs col) := by
      simpa only [coefficientSlot_work] using csStored col hc
    simpa only [reduceRowSlot_work,reduceRowWork,ite_true] using stored.frame
      (coeffOther _ (by omega) (by omega) (by omega) (by omega))
  have coeffTarget : ∀ col, col < j → StoresInt coeffStart (reduceRowSlot true k col) (ct col) := by
    intro col hc
    have stored : StoresInt state (workSlot (64+8*k+col)) (ct col) := by
      simpa only [coefficientSlot_work] using ctStored col hc
    simpa only [reduceRowSlot_work,reduceRowWork,ite_true] using stored.frame
      (coeffOther _ (by omega) (by omega) (by omega) (by omega))
  have pivotStart : StoresInt coeffStart (workSlot (64 + 8 * k + j)) (pivot-q*d) := by
    have := pivotStored.frame (by rw [coefficientSlot_work]; exact coeffOther _ (by omega) (by omega) (by omega) (by omega))
    simpa only [coefficientSlot_work] using this
  have rowPart : ∃ coeffEnd finish coeffSteps coeffCycles,
      Runs Program.image coeffStart coeffEnd coeffSteps coeffCycles ∧
      Runs Program.image coeffEnd finish 1 1 ∧
      coeffCycles ≤ coefRowCost j ∧
      RowRegisters coeffStart coeffEnd ∧ RowMemory coeffStart coeffEnd true k j ∧
      (∀ col, col < j → StoresInt coeffEnd (reduceRowSlot true k col) (ct col - q*cs col)) ∧
      finish.pc = BitVec.ofNat 64 (4096+4*288) ∧
      (∀ reg, finish.getReg reg = coeffEnd.getReg reg) ∧
      (∀ address, finish.getMem address = coeffEnd.getMem address) := by
    by_cases empty : j = 0
    · subst j
      obtain ⟨tailRun,tailPc,tailRegs,tailMem⟩ :=
        run_rowTail coeffStart 260 (BitVec.ofInt 21 112) 288 (by decide) (by simpa using headPc.1) (by rfl) (by decide)
      exact ⟨coeffStart,_,0,0,Runs.zero _ _,tailRun,by simp [coefRowCost],fun _ _ _ => rfl,
        fun _ _ _ _ _ => SlotMemoryEq.refl _ _,fun col hc => by omega,tailPc,tailRegs,tailMem⟩
    · obtain ⟨coeffEnd,coeffSteps,coeffCycles,coeffRun,coeffCost,inv⟩ :=
        run_coefRow coeffStart k j q cs ct (by omega) (by omega) (by omega) (by omega)
          (by simpa only [empty,ite_false,reduceRowIndex,↓reduceIte] using headPc.1)
          headPc.2.1
          ((headRegs .x19 (by simp [MainRegister]) (by decide)).trans rk)
          ((headRegs .x20 (by simp [MainRegister]) (by decide)).trans rj)
          ((headPc.2.2.1 .x16 (by decide)).trans basisResult.qReg)
          coeffQ coeffSource coeffTarget qBound
          (by simpa [coordinateSourceBits] using csBound)
          (by simpa [coordinateUpdateBits] using ctBound)
      obtain ⟨tailRun,tailPc,tailRegs,tailMem⟩ :=
        run_rowTail coeffEnd 281 (BitVec.ofInt 21 28) 288 (by decide)
          (by simpa only [lt_self_iff_false,ite_false] using inv.pc) (by rfl) (by decide)
      refine ⟨coeffEnd,_,coeffSteps,coeffCycles,coeffRun,tailRun,?_,
        inv.registers,inv.memory,?_,tailPc,tailRegs,tailMem⟩
      · unfold coefRowCost; rw [if_neg empty]; omega
      · intro col hc
        simpa only [hc,ite_true] using inv.targetStored col hc
  obtain ⟨coeffEnd,finish,coeffSteps,coeffCycles,coeffRun,tailRun,rowCost,
    coeffRegsH,coeffMemH,coeffTargets,tailPc,tailRegs,tailMem⟩ := rowPart
  have coeffRegs : RowRegisters state coeffEnd := fun reg h ne =>
    (coeffRegsH reg h ne).trans (headRegs reg h ne)
  have coeffMemory : ColumnMemory state coeffEnd k j :=
    headMemory.trans (coeffMemH.columnMemory (by omega) (by omega))
  have tailFrame (address : BitVec 64) : SlotMemoryEq coeffEnd finish address :=
    fun _ _ => tailMem _
  refine ⟨finish,basisSteps+2+coeffSteps+1,
    basisCycles+2+coeffCycles+1,
    (((basisRun).thenDo
      (run_coefficientHead basisEnd basisPc)).thenDo coeffRun).thenDo tailRun,
    by
      have nb : 16 + 11 * n ≤ 104 := by omega
      unfold reductionRowTailBudget
      omega,tailPc,?_,?_,?_,?_,coeffMemory.trans (ColumnMemory.of_memory k j tailMem)⟩
  · intro col hc
    have first := basisResult.targetStored col hc
    have second : coeffStart.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col-q*bs col) :=
      (shadow_of_frame (headFrame _)).trans first
    rw [tailMem, basisSlot_work]
    rw [basisSlot_work] at second
    refine (shadow_of_frame ?_).trans second
    apply coeffMemH _ (by omega) (by omega) (by omega)
    intro c h; simp only [reduceRowWork,ite_true]; omega
  · intro col hc
    have first : StoresInt coeffEnd (workSlot (64+8*k+col)) (ct col-q*cs col) := by
      simpa only [reduceRowSlot_work,reduceRowWork,ite_true] using coeffTargets col hc
    rw [coefficientSlot_work]
    exact first.frame (tailFrame _)
  · rw [coefficientSlot_work]
    refine (pivotStart.frame ?_).frame (tailFrame _)
    apply coeffMemH _ (by omega) (by omega) (by omega)
    intro c h; simp only [reduceRowWork,ite_true]; omega
  · intro reg main ne
    exact (tailRegs reg).trans (coeffRegs reg main ne)

end HermiteSVP.RiscvCandidate.MainExecution
