import RiscvCandidate.MainReduceStored
import RiscvCandidate.MainReduceProbe
import RiscvCandidate.MainReduceQuotient

/-! One actual RV64 size-reduction column, including its no-op branch. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure ColumnBounds {n : Nat} (s : LLLState n n) (j k : Fin n) : Prop where
  sourceBasis : ∀ c, ((s.b.getRow j).get c).natAbs ≤ 2^19
  targetBasis : ∀ c, ((s.b.getRow k).get c).natAbs ≤ 2^52
  sourceCoeff : ∀ c : Fin n, c.val < j.val → ((s.ν.getRow j).get c).natAbs ≤ 2^(35*c.val+34)
  targetCoeff : ∀ c : Fin n, c.val < j.val → ((s.ν.getRow k).get c).natAbs ≤ 2^(35*c.val+62)
  pivot : ((s.ν.getRow k).get j).natAbs ≤ 2 ^ reductionCoefficientBits k.val (j.val+1)
  quotient : (columnQuotient s j k).natAbs ≤ 2 ^ reductionPrefixBits k.val (j.val+1)
  positive : 0 < s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  determinant : s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ ≤ 2 ^ (35 * (j.val+1))

structure ReduceColumnResult {n : Nat} (start finish : State)
    (s : LLLState n n) (j k : Fin n) (hjk : j.val < k.val) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  native : NativeStored finish (s.sizeReduceColumn j k hjk)
  registers : ColumnRegisters start finish
  memory : ColumnMemory start finish k.val j.val

private theorem grow_bound {a p q : Nat} (bound : a ≤ 2^p) (le : p ≤ q) :
    a ≤ 2^q := bound.trans (Nat.pow_le_pow_right (by decide) le)

theorem run_reducingColumnBody {n : Nat} (state : State) (s : LLLState n n)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*1893))
    (r3 : state.getReg .x3 = state.getMem (workSlot 256 + 8))
    (r4 : state.getReg .x4 = state.getMem (workSlot (192 + (j.val+1)) + 8))
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + (j.val+1)))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j.val)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j.val+1))
    (before : NativeStored state s) (bounds : ColumnBounds s j k)
    (doubleStored : StoresInt state (workSlot 256) (2*(s.ν.getRow k).get j))
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionDivisionBudget k.val (j.val+1) + reductionRowBudget j.val + reductionQuotientPrepBudget k.val (j.val+1) ∧
      (¬columnReduces s j k → cycles ≤ reductionDivisionBudget k.val (j.val+1)) ∧
      ReduceColumnResult state finish s j k hjk := by
  let a := (s.ν.getRow k).get j
  let d := s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩
  let q := columnQuotient s j k
  have aBound : a.natAbs ≤ 2^273 := grow_bound bounds.pivot (by
    unfold reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
    have := j.isLt
    have := k.isLt
    omega)
  have dBound : d ≤ 2 ^ (35 * (j.val+1)) := bounds.determinant
  have qBound : q.natAbs ≤ 2^29 := grow_bound bounds.quotient (by
    unfold reductionPrefixBits reductionInitialBits reductionGrowthBits
    have := k.isLt
    omega)
  have qSmall : q.natAbs ≤ 2^27 := grow_bound bounds.quotient (by
    unfold reductionPrefixBits reductionInitialBits reductionGrowthBits
    have := k.isLt
    omega)
  have doubleBound : (2*a).natAbs ≤ 2^(reductionCoefficientBits k.val (j.val+1)+1) := by
    simpa only [Nat.add_comm 1] using
      mul_abs_pow_bound 2 a 1 (reductionCoefficientBits k.val (j.val+1)) (by decide) bounds.pivot
  have numeratorBound : (2*a+(d:Int)).natAbs ≤ 2 ^ reductionDividendBits k.val (j.val+1) := by
    unfold reductionDividendBits
    apply add_abs_pow_bound _ _ (reductionCoefficientBits k.val (j.val+1) + 1)
    · simpa only [Nat.add_comm 1] using
        mul_abs_pow_bound 2 a 1 (reductionCoefficientBits k.val (j.val+1)) (by decide) bounds.pivot
    · exact grow_bound dBound (by unfold reductionCoefficientBits; omega)
  obtain ⟨quotientEnd,quotientSteps,quotientCycles,quotientRun,quotientCost,quotientResult⟩ :=
    run_nearestQuotient state (j.val+1) k.val a d pc r3 r4 r10 r11 (by have := j.isLt; omega) (by have := k.isLt; omega)
      doubleStored (by simpa only [determinantSlot_work] using before.determinants ⟨j.val+1,by omega⟩)
      oneStored doubleBound numeratorBound bounds.quotient dBound bounds.positive sp
  have lowFrame : ∀ index, index < 256 → SlotMemoryEq state quotientEnd (workSlot index) := by
    intro index hi
    apply quotientResult.effect.memory index (by omega)
    simp; omega
  have afterQ := before.workFrame nle lowFrame
  have qRegs := quotientResult.effect.main
  by_cases reduce : columnReduces s j k
  swap
  · have qz : LLLState.nearestQuotient a d = 0 := not_not.mp reduce
    refine ⟨quotientEnd,quotientSteps,quotientCycles,quotientRun,
      by unfold reductionQuotientPrepBudget at quotientCost; omega,
      fun _ => by unfold reductionQuotientPrepBudget at quotientCost; omega,?_,?_,?_,?_⟩
    · have p := quotientResult.pc
      rw [if_pos qz] at p
      exact p
    · rw [column_noop s j k hjk reduce]
      exact afterQ
    · exact qRegs.column
    · exact quotientResult.effect.columnMemory k.val j.val
        (by intro index hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega)
  have qnz : LLLState.nearestQuotient a d ≠ 0 := reduce
  have quotientPc : quotientEnd.pc = BitVec.ofNat 64 (4096+4*214) := by
    have p := quotientResult.pc
    rw [if_neg qnz] at p
    exact p
  have sourceBasis : ∀ col, col < n →
      quotientEnd.getMem (basisSlot j.val col) = BitVec.ofInt 64 (rowValue s.b j col) := by
    intro col hc
    simpa only [rowValue,hc,dif_pos] using afterQ.basis j ⟨col,hc⟩
  have targetBasis : ∀ col, col < n →
      quotientEnd.getMem (basisSlot k.val col) = BitVec.ofInt 64 (rowValue s.b k col) := by
    intro col hc
    simpa only [rowValue,hc,dif_pos] using afterQ.basis k ⟨col,hc⟩
  have sourceCoeff : ∀ col, col < j.val →
      StoresInt quotientEnd (coefficientSlot j.val col) (rowValue s.ν j col) := by
    intro col hc
    have cn : col < n := by have := j.isLt; omega
    simpa only [rowValue,cn,dif_pos] using afterQ.coefficients j ⟨col,cn⟩
      (by change col ≤ j.val; omega)
  have targetCoeff : ∀ col, col < j.val →
      StoresInt quotientEnd (coefficientSlot k.val col) (rowValue s.ν k col) := by
    intro col hc
    have cn : col < n := by have := j.isLt; omega
    simpa only [rowValue,cn,dif_pos] using afterQ.coefficients k ⟨col,cn⟩
      (by change col ≤ k.val; omega)
  have rowBound (matrix : Hex.Matrix Int n n) (row : Fin n) (bits : Nat)
      (bound : ∀ col : Fin n, ((matrix.getRow row).get col).natAbs ≤ 2^bits) :
      ∀ col, col < n → (rowValue matrix row col).natAbs ≤ 2^bits := by
    intro col hc
    simpa only [rowValue,hc,dif_pos] using bound ⟨col,hc⟩
  have sourceB := rowBound s.b j 19 bounds.sourceBasis
  have targetB := rowBound s.b k 52 bounds.targetBasis
  have sourceC (c : Nat) (hc : c < j.val) : (rowValue s.ν j c).natAbs ≤ 2^(35*c+34) := by
    have cn : c < n := Nat.lt_trans hc j.isLt
    simpa only [rowValue,cn,dif_pos] using bounds.sourceCoeff ⟨c,cn⟩ hc
  have targetC (c : Nat) (hc : c < j.val) : (rowValue s.ν k c).natAbs ≤ 2^(35*c+62) := by
    have cn : c < n := Nat.lt_trans hc j.isLt
    simpa only [rowValue,cn,dif_pos] using bounds.targetCoeff ⟨c,cn⟩ hc
  obtain ⟨finish,rowSteps,rowCycles,rowRun,rowCost,rowResult⟩ :=
    run_reduceRows quotientEnd n k.val j.val q d a
      (rowValue s.b j) (rowValue s.b k) (rowValue s.ν j) (rowValue s.ν k)
      quotientPc
      ((qRegs .x18 (by simp [MainRegister])).trans rn)
      ((qRegs .x19 (by simp [MainRegister])).trans rk)
      ((qRegs .x20 (by simp [MainRegister])).trans rj)
      ((qRegs .x24 (by simp [MainRegister])).trans rnext)
      (by have := k.isLt; omega) nle k.isLt hjk
      (quotientResult.stored qnz) qnz (afterQ.determinants ⟨j.val+1,by omega⟩)
      (afterQ.coefficients k j (by omega)) sourceBasis targetBasis sourceCoeff targetCoeff
      qBound dBound (grow_bound bounds.pivot (by
        unfold reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
        have := k.isLt
        omega))
      (grow_bound (mul_abs_pow_bound q d 27 (35*(j.val+1)) qSmall dBound) (by omega))
      sourceB targetB
      (fun col hc => grow_bound (mul_abs_pow_bound q _ 29 19 qBound (sourceB col hc)) (by decide))
      sourceC targetC
      (fun col hc => grow_bound (mul_abs_pow_bound q _ 27 (35*col+34) qSmall (sourceC col hc)) (by omega))
      ((qRegs .x2 (by simp [MainRegister])).trans sp)
  refine ⟨finish,quotientSteps+rowSteps,quotientCycles+rowCycles,
    quotientRun.thenDo rowRun,by omega,fun no => absurd reduce no,rowResult.pc,?_,?_,?_⟩
  · exact nativeStored_of_rows quotientEnd finish s j k hjk nle reduce afterQ rowResult
  · exact qRegs.column.trans rowResult.registers.column
  · exact (quotientResult.effect.columnMemory k.val j.val
      (by intro index hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega)).trans rowResult.memory

theorem run_reduceColumn {n : Nat} (state : State) (s : LLLState n n)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*176))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j.val)
    (before : NativeStored state s) (bounds : ColumnBounds s j k)
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionColumnCycleBudget k.val j.val - 3 ∧
      (¬columnReduces s j k → cycles ≤ reductionProbeBudget k.val (j.val+1) + reductionDivisionBudget k.val (j.val+1) + 1) ∧
      ReduceColumnResult state finish s j k hjk := by
  let headerEnd := probeHeader state
  have header := probeHeader_fields state j.val pc rj
  have headerRegs : ColumnRegisters state headerEnd := fun reg _ _ n24 => header.2.2.1 reg n24
  have headerMemory := ColumnMemory.of_memory k.val j.val header.2.2.2
  have headerFrame (address : BitVec 64) : SlotMemoryEq state headerEnd address :=
    fun _ _ => header.2.2.2 _
  have headerNative := before.workFrame nle (fun _ _ => headerFrame _)
  obtain ⟨probeEnd,probeSteps,probeCycles,probeRun,probeCost,probeResult⟩ :=
    run_probe headerEnd k.val j.val ((s.ν.getRow k).get j)
      (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) header.1
      ((header.2.2.1 .x19 (by decide)).trans rk)
      ((header.2.2.1 .x20 (by decide)).trans rj) header.2.1
      (by have := k.isLt; omega) (by have := j.isLt; omega)
      (headerNative.coefficients k j (by omega))
      (headerNative.determinants ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)
      bounds.pivot bounds.determinant
      ((header.2.2.1 .x2 (by decide)).trans sp)
  have probeRegs : ColumnRegisters state probeEnd := headerRegs.trans probeResult.effect.main.column
  have probeMemory : ColumnMemory state probeEnd k.val j.val :=
    headerMemory.trans (probeResult.effect.columnMemory k.val j.val
      (by intro index hi; simp only [List.mem_singleton] at hi; subst index; omega))
  have probeNative := headerNative.workFrame nle (fun index hi =>
    probeResult.effect.memory index (by omega) (by simp; omega))
  have probeOne := probeResult.effect.frame 282 (by decide) (by simp) (oneStored.frame (headerFrame _))
  obtain ⟨finish,bodySteps,bodyCycles,bodyRun,bodyCost,bodyNoop,bodyResult⟩ :=
    run_reducingColumnBody probeEnd s j k hjk nle probeResult.pc probeResult.x3 probeResult.x4
      probeResult.x10 probeResult.x11
      ((probeRegs .x18 (by simp [MainRegister]) (by decide) (by decide)).trans rn)
      ((probeRegs .x19 (by simp [MainRegister]) (by decide) (by decide)).trans rk)
      ((probeRegs .x20 (by simp [MainRegister]) (by decide) (by decide)).trans rj)
      ((probeResult.effect.main .x24 (by simp [MainRegister])).trans header.2.1)
      probeNative bounds probeResult.doubled probeOne
      ((probeRegs .x2 (by simp [MainRegister]) (by decide) (by decide)).trans sp)
  exact ⟨finish,1+probeSteps+bodySteps,1+probeCycles+bodyCycles,
    ((run_probeHeader state pc).thenDo probeRun).thenDo bodyRun,by unfold reductionColumnCycleBudget; omega,
    (fun no => by have := bodyNoop no; omega),bodyResult.pc,bodyResult.native,probeRegs.trans bodyResult.registers,
    probeMemory.trans bodyResult.memory⟩

end HermiteSVP.RiscvCandidate.MainExecution
