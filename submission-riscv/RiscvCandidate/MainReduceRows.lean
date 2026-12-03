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
    (pc : state.pc = BitVec.ofNat 64 (4096+4*214))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j+1))
    (hn : 0 < n) (nle : n ≤ 8) (hk : k < n) (hjk : j < k)
    (qStored : StoresInt state (workSlot 272) q) (qnz : q ≠ 0)
    (dStored : StoresInt state (determinantSlot (j+1)) d)
    (pivotStored : StoresInt state (coefficientSlot k j) pivot)
    (bsStored : ∀ col, col < n → state.getMem (basisSlot j col) = BitVec.ofInt 64 (bs col))
    (btStored : ∀ col, col < n → state.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col))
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
    run_reduceBasisRow basisStart k j n q bs bt hn nle (by omega) (by omega) (by omega) reset.1
      ((resetRegs .x19 (by simp [MainRegister]) (by decide)).trans rk)
      ((resetRegs .x20 (by simp [MainRegister]) (by decide)).trans rj)
      ((resetRegs .x18 (by simp [MainRegister]) (by decide)).trans rn)
      (by simpa only [temporarySlot_work] using qStored.frame (resetFrame _)) qnz
      (fun col hc => (shadow_of_frame (resetFrame _)).trans (bsStored col hc))
      (fun col hc => (shadow_of_frame (resetFrame _)).trans (btStored col hc))
      qBound
  have basisPc : basisEnd.pc = BitVec.ofNat 64 (4096+4*240) := by
    exact basisResult.pc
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
  have q272 : StoresInt coeffStart (workSlot 272) q := by
    simpa only [temporarySlot_work] using coeffQ
  have dStart : StoresInt coeffStart (workSlot (192 + (j+1))) d := by
    have := dStored.frame (by rw [determinantSlot_work]; exact coeffOther _ (by omega) (by omega) (by omega) (by omega))
    simpa only [determinantSlot_work] using this
  have pivotStart : StoresInt coeffStart (workSlot (64 + 8 * k + j)) pivot := by
    have := pivotStored.frame (by rw [coefficientSlot_work]; exact coeffOther _ (by omega) (by omega) (by omega) (by omega))
    simpa only [coefficientSlot_work] using this
  have rowPivot : ∃ coeffEnd finish coeffSteps coeffCycles pivotSteps pivotCycles,
      Runs Program.image coeffStart coeffEnd coeffSteps coeffCycles ∧
      Runs Program.image coeffEnd finish pivotSteps pivotCycles ∧
      coeffCycles + pivotCycles ≤ coefRowCost j + pivotCycleBudget (35*(j+1)) (35*(j+1)+27) ∧
      RowRegisters coeffStart coeffEnd ∧ RowMemory coeffStart coeffEnd true k j ∧
      (∀ col, col < j → StoresInt coeffEnd (reduceRowSlot true k col) (ct col - q*cs col)) ∧
      PivotResult coeffEnd finish k j (pivot-q*d) := by
    by_cases empty : j = 0
    · subst j
      obtain ⟨finish,pivotSteps,pivotCycles,pivotRun,pivotCost,stored,fpc,main,frame⟩ :=
        run_zeroPivot coeffStart k (0+1) q d pivot (max (35*(0+1)) (35*(0+1)+27)) (by omega) (by omega)
          (by omega)
          (by simpa using headPc.1)
          ((headRegs .x19 (by simp [MainRegister]) (by decide)).trans rk)
          ((headRegs .x24 (by simp [MainRegister]) (by decide)).trans rnext)
          ((headPc.2.2.1 .x16 (by decide)).trans basisResult.qReg)
          dStart (by simpa using pivotStart)
          qBound (dBound.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
          (pivotBound.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
      refine ⟨coeffStart,finish,0,0,pivotSteps,pivotCycles,Runs.zero _ _,pivotRun,
        by simp only [coefRowCost,ite_true,pivotCycleBudget]; omega,fun _ _ _ => rfl,
        fun _ _ _ _ _ => SlotMemoryEq.refl _ _,fun col hc => by omega,?_⟩
      refine ⟨by rw [coefficientSlot_work, Nat.add_zero]; exact stored,fpc,main,?_⟩
      intro index hi outside offset ho
      apply frame
      intro w hw o oo
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,reduceRowWork,ite_true] at outside
      exact (ws_ne index _ offset o hi (by omega) ho oo (by omega))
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
      have memEnd : ∀ index, index < 288 → index ≠ 259 → index ≠ 260 →
          (∀ col, col < j → index ≠ 64 + 8 * k + col) → SlotMemoryEq coeffStart coeffEnd (workSlot index) := by
        intro index hi n9 n0 outside
        exact inv.memory index hi n9 n0 (fun col hc => by simp [reduceRowWork]; exact outside col hc)
      obtain ⟨finish,pivotSteps,pivotCycles,pivotRun,pivotCost,stored,fpc,main,frame⟩ :=
        run_coefPivot coeffEnd k j (j+1) q d pivot (max (35*(j+1)) (35*(j+1)+27)) (by omega) (by omega)
          (by omega) (by omega)
          (by simpa only [lt_self_iff_false,ite_false] using inv.pc) inv.base
          ((inv.registers .x24 (by simp [MainRegister]) (by decide)).trans
            ((headRegs .x24 (by simp [MainRegister]) (by decide)).trans rnext))
          inv.qReg
          (dStart.frame (memEnd _ (by omega) (by omega) (by omega) (fun col hc => by omega)))
          (pivotStart.frame (memEnd _ (by omega) (by omega) (by omega) (fun col hc => by omega)))
          qBound (dBound.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
          (pivotBound.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
      refine ⟨coeffEnd,finish,coeffSteps,coeffCycles,pivotSteps,pivotCycles,coeffRun,pivotRun,?_,
        inv.registers,inv.memory,?_,?_⟩
      · unfold coefRowCost pivotCycleBudget; rw [if_neg empty]; omega
      · intro col hc
        simpa only [hc,ite_true] using inv.targetStored col hc
      · refine ⟨by simpa only [coefficientSlot_work] using stored,fpc,main,?_⟩
        intro index hi outside offset ho
        apply frame
        intro w hw o oo
        simp only [List.mem_singleton] at hw
        subst hw
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,reduceRowWork,ite_true] at outside
        exact (ws_ne index _ offset o hi (by omega) ho oo (by omega))
  obtain ⟨coeffEnd,finish,coeffSteps,coeffCycles,pivotSteps,pivotCycles,coeffRun,pivotRun,rowCost,
    coeffRegsH,coeffMemH,coeffTargets,pivotResult⟩ := rowPivot
  have coeffRegs : RowRegisters state coeffEnd := fun reg h ne =>
    (coeffRegsH reg h ne).trans (headRegs reg h ne)
  have coeffMemory : ColumnMemory state coeffEnd k j :=
    headMemory.trans (coeffMemH.columnMemory (by omega) (by omega))
  refine ⟨finish,1+basisSteps+2+coeffSteps+pivotSteps,
    1+basisCycles+2+coeffCycles+pivotCycles,
    ((((run_reductionReset state pc).thenDo basisRun).thenDo
      (run_coefficientHead basisEnd basisPc)).thenDo coeffRun).thenDo pivotRun,
    by
      have nb : 17 + 11 * n ≤ 105 := by omega
      unfold reductionRowBudget
      omega,?_,?_,?_,pivotResult.stored,?_,coeffMemory.trans pivotResult.effect.pivotMemory⟩
  · exact pivotResult.pc
  · intro col hc
    have first := basisResult.targetStored col hc
    have second : coeffStart.getMem (basisSlot k col) = BitVec.ofInt 64 (bt col-q*bs col) :=
      (shadow_of_frame (headFrame _)).trans first
    have third : coeffEnd.getMem (workSlot (8*k+col)) = BitVec.ofInt 64 (bt col-q*bs col) := by
      rw [basisSlot_work] at second
      refine (shadow_of_frame ?_).trans second
      apply coeffMemH _ (by omega) (by omega) (by omega)
      intro c h; simp only [reduceRowWork,ite_true]; omega
    rw [basisSlot_work]
    refine (shadow_of_frame ?_).trans third
    apply pivotResult.effect.memory _ (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,reduceRowWork,ite_true]
    omega
  · intro col hc
    have first : StoresInt coeffEnd (workSlot (64+8*k+col)) (ct col-q*cs col) := by
      simpa only [reduceRowSlot_work,reduceRowWork,ite_true] using coeffTargets col hc
    rw [coefficientSlot_work]
    apply pivotResult.effect.frame _ (by omega) _ first
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,reduceRowWork,ite_true]
    omega
  · intro reg main ne
    exact (pivotResult.effect.main reg main.1).trans (coeffRegs reg main ne)

end HermiteSVP.RiscvCandidate.MainExecution
