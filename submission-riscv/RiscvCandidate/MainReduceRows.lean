import RiscvCandidate.MainReduceMemory
import RiscvCandidate.MainReduceControl
import RiscvCandidate.MainReducePivot
import RiscvCandidate.ReductionCycles

/-! Full basis-row, coefficient-prefix, and pivot updates after quotient selection. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure ReduceRowsResult (start finish : State) (n k j : Nat) (q d pivot : Int)
    (bs bt cs ct : Nat → Int) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  basis : ∀ col, col < n → StoresInt finish (basisSlot k col) (bt col-q*bs col)
  coefficients : ∀ col, col < j → StoresInt finish (coefficientSlot k col) (ct col-q*cs col)
  pivot : StoresInt finish (coefficientSlot k j) (pivot-q*d)
  registers : RowRegisters start finish
  memory : ColumnMemory start finish k j

theorem run_reduceRows (state : State) (n k j : Nat) (q d pivot : Int)
    (bs bt cs ct : Nat → Int)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*214))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j+1))
    (hn : 0 < n) (nle : n ≤ 8) (hk : k < n) (hjk : j < k)
    (qStored : StoresInt state (workSlot 272) q)
    (dStored : StoresInt state (determinantSlot (j+1)) d)
    (pivotStored : StoresInt state (coefficientSlot k j) pivot)
    (bsStored : ∀ col, col < n → StoresInt state (basisSlot j col) (bs col))
    (btStored : ∀ col, col < n → StoresInt state (basisSlot k col) (bt col))
    (csStored : ∀ col, col < j → StoresInt state (coefficientSlot j col) (cs col))
    (ctStored : ∀ col, col < j → StoresInt state (coefficientSlot k col) (ct col))
    (qBound : q.natAbs ≤ 2^29) (dBound : d.natAbs ≤ 2^(35*(j+1)))
    (pivotBound : pivot.natAbs ≤ 2^(35*(j+1)+27)) (qdBound : (q*d).natAbs ≤ 2^(35*(j+1)+27))
    (bsBound : ∀ col, col < n → (bs col).natAbs ≤ 2^19)
    (btBound : ∀ col, col < n → (bt col).natAbs ≤ 2^52)
    (qbsBound : ∀ col, col < n → (q*bs col).natAbs ≤ 2^52)
    (csBound : ∀ col, col < j → (cs col).natAbs ≤ 2^(35*col+34))
    (ctBound : ∀ col, col < j → (ct col).natAbs ≤ 2^(35*col+62))
    (qcsBound : ∀ col, col < j → (q*cs col).natAbs ≤ 2^(35*col+62))
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionRowBudget j ∧
      ReduceRowsResult state finish n k j q d pivot bs bt cs ct := by
  let basisStart := reductionReset state
  have reset := reductionReset_fields state pc
  have resetFrame (address : BitVec 64) : SlotMemoryEq state basisStart address :=
    fun _ _ => reset.2.2.2 _
  have resetRegs : RowRegisters state basisStart := fun reg _ ne => reset.2.2.1 reg ne
  have resetMemory : ColumnMemory state basisStart k j := ColumnMemory.of_memory k j reset.2.2.2
  obtain ⟨basisEnd,basisSteps,basisCycles,basisRun,basisCost,basisResult⟩ :=
    run_reduceRowPrefix false basisStart k j n n q bs bt hn nle (by omega)
      (by omega) (by omega) (by omega) reset.1 reset.2.1
      ((resetRegs .x19 (by simp [MainRegister]) (by decide)).trans rk)
      ((resetRegs .x20 (by simp [MainRegister]) (by decide)).trans rj)
      ((resetRegs .x18 (by simp [MainRegister]) (by decide)).trans rn)
      (by simpa only [temporarySlot_work] using qStored.frame (resetFrame _))
      (fun col hc => by simpa only [reduceRowSlot,reduceRowBase,Bool.false_eq_true,ite_false,basisSlot,matrixSlot] using
        (bsStored col hc).frame (resetFrame _))
      (fun col hc => by simpa only [reduceRowSlot,reduceRowBase,Bool.false_eq_true,ite_false,basisSlot,matrixSlot] using
        (btStored col hc).frame (resetFrame _))
      qBound (by simpa [coordinateSourceBits] using bsBound) (by simpa [coordinateUpdateBits] using btBound)
      (by simpa [coordinateUpdateBits] using qbsBound)
      ((resetRegs .x2 (by simp [MainRegister]) (by decide)).trans sp)
  have basisPc : basisEnd.pc = BitVec.ofNat 64 (4096+4*240) := by
    simpa only [lt_self_iff_false,ite_false,reduceRowTailIndex,Bool.false_eq_true,↓reduceIte] using basisResult.pc
  have basisRegs : RowRegisters state basisEnd := fun reg h ne =>
    (basisResult.registers reg h ne).trans (resetRegs reg h ne)
  have basisMemory : ColumnMemory state basisEnd k j :=
    resetMemory.trans (basisResult.memory.columnMemory nle (by simp))
  have basisOther (index : Nat) (hi : index < 288) (hlo : 64 ≤ index)
      (h3 : index ≠ 259) (h4 : index ≠ 260) :
      SlotMemoryEq state basisEnd (workSlot index) := by
    apply (resetFrame _).trans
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
  have coeffRunExists :
      ∃ coeffEnd coeffSteps coeffCycles, Runs Program.image coeffStart coeffEnd coeffSteps coeffCycles ∧
        coeffCycles ≤ rowPrefixCost true j ∧ ReduceRowProgress coeffStart coeffEnd true k j j j q cs ct := by
    by_cases empty : j = 0
    · subst j
      refine ⟨coeffStart,0,0,Runs.zero _ _,by omega,?_,headPc.2.1,coeffQ,?_,?_,?_,?_⟩
      · simpa only [lt_self_iff_false,ite_false,reduceRowTailIndex,↓reduceIte] using headPc.1
      · intro col hc; omega
      · intro col hc; omega
      · intro reg _ _; rfl
      · intro index _ _ _ _; exact SlotMemoryEq.refl _ _
    · apply run_reduceRowPrefix true coeffStart k j j j q cs ct (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      · simpa only [empty,ite_false,reduceRowIndex,↓reduceIte] using headPc.1
      · exact headPc.2.1
      · exact (headRegs .x19 (by simp [MainRegister]) (by decide)).trans rk
      · exact (headRegs .x20 (by simp [MainRegister]) (by decide)).trans rj
      · exact (headRegs .x20 (by simp [MainRegister]) (by decide)).trans rj
      · exact coeffQ
      · exact coeffSource
      · exact coeffTarget
      · exact qBound
      · simpa [coordinateSourceBits] using csBound
      · simpa [coordinateUpdateBits] using ctBound
      · simpa [coordinateUpdateBits] using qcsBound
      · exact (headRegs .x2 (by simp [MainRegister]) (by decide)).trans sp
  obtain ⟨coeffEnd,coeffSteps,coeffCycles,coeffRun,coeffCost,coeffResult⟩ := coeffRunExists
  have coeffPc : coeffEnd.pc = BitVec.ofNat 64 (4096+4*267) := by
    simpa only [lt_self_iff_false,ite_false,reduceRowTailIndex,↓reduceIte] using coeffResult.pc
  have coeffRegs : RowRegisters state coeffEnd := fun reg h ne =>
    (coeffResult.registers reg h ne).trans (headRegs reg h ne)
  have coeffMemory : ColumnMemory state coeffEnd k j :=
    headMemory.trans (coeffResult.memory.columnMemory (by omega) (by omega))
  have pivotFrame : SlotMemoryEq state coeffEnd (coefficientSlot k j) := by
    rw [coefficientSlot_work]
    apply (coeffOther _ (by omega) (by omega) (by omega) (by omega)).trans
    apply coeffResult.memory _ (by omega) (by omega) (by omega)
    intro col hc
    simpa only [reduceRowWork,ite_true] using
      reduceRowWork_ne true k j k col (by omega) (by omega) (Or.inr (by omega))
  have dFrame : SlotMemoryEq state coeffEnd (determinantSlot (j+1)) := by
    rw [determinantSlot_work]
    apply (coeffOther _ (by omega) (by omega) (by omega) (by omega)).trans
    apply coeffResult.memory _ (by omega) (by omega) (by omega)
    intro col hc; simp only [reduceRowWork,ite_true]; omega
  obtain ⟨finish,pivotSteps,pivotCycles,pivotRun,pivotCost,pivotResult⟩ :=
    run_pivot coeffEnd k j (j+1) q d pivot (35*(j+1)) (35*(j+1)+27) (by omega) (by omega) coeffPc
      ((coeffRegs .x19 (by simp [MainRegister]) (by decide)).trans rk)
      ((coeffRegs .x20 (by simp [MainRegister]) (by decide)).trans rj)
      ((coeffRegs .x24 (by simp [MainRegister]) (by decide)).trans rnext)
      (by omega) (by omega) (by omega)
      (by simpa only [temporarySlot_work] using coeffResult.quotientStored)
      (by simpa only [determinantSlot_work] using dStored.frame dFrame)
      (pivotStored.frame pivotFrame) qBound dBound pivotBound qdBound
      ((coeffRegs .x2 (by simp [MainRegister]) (by decide)).trans sp)
  refine ⟨finish,1+basisSteps+2+coeffSteps+pivotSteps,
    1+basisCycles+2+coeffCycles+pivotCycles,
    ((((run_reductionReset state pc).thenDo basisRun).thenDo
      (run_coefficientHead basisEnd basisPc)).thenDo coeffRun).thenDo pivotRun,
    by
      rw [rowPrefixCost_basis] at basisCost
      unfold reductionRowBudget
      omega,?_,?_,?_,pivotResult.stored,?_,coeffMemory.trans pivotResult.effect.pivotMemory⟩
  · exact pivotResult.pc
  · intro col hc
    have first : StoresInt basisEnd (basisSlot k col) (bt col-q*bs col) := by
      simpa only [hc,ite_true,reduceRowSlot,reduceRowBase,Bool.false_eq_true,ite_false,basisSlot,matrixSlot] using
        basisResult.targetStored col hc
    have second := first.frame (headFrame _)
    have third : StoresInt coeffEnd (workSlot (8*k+col)) (bt col-q*bs col) := by
      rw [basisSlot_work] at second
      apply second.frame
      apply coeffResult.memory _ (by omega) (by omega) (by omega)
      intro c h; simp only [reduceRowWork,ite_true]; omega
    rw [basisSlot_work]
    apply pivotResult.effect.frame _ (by omega) _ third
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,reduceRowWork,ite_true]
    omega
  · intro col hc
    have first : StoresInt coeffEnd (workSlot (64+8*k+col)) (ct col-q*cs col) := by
      simpa only [hc,ite_true,reduceRowSlot_work,reduceRowWork] using coeffResult.targetStored col hc
    rw [coefficientSlot_work]
    apply pivotResult.effect.frame _ (by omega) _ first
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,reduceRowWork,ite_true]
    omega
  · intro reg main ne
    exact (pivotResult.effect.main reg main).trans (coeffRegs reg main ne)

end HermiteSVP.RiscvCandidate.MainExecution
