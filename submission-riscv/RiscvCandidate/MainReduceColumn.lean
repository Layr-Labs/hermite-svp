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

/-- What one column reads: the basis, the pivot coefficient `ν[k][j]` and the determinants. The
lower coefficients of row `k` may still be pending (lazy catch-up). -/
structure LazyView {n : Nat} (state : State) (s : LLLState n n) (j k : Fin n) : Prop where
  basis : ShadowStored state s.b
  pivot : StoresInt state (coefficientSlot k.val j.val) ((s.ν.getRow k).get j)
  determinants : DeterminantsStored state s

theorem LazyView.workFrame {n : Nat} {start finish : State} {s : LLLState n n} {j k : Fin n}
    (view : LazyView start s j k) (nle : n ≤ 8)
    (frame : ∀ index, index < 256 → SlotMemoryEq start finish (workSlot index)) :
    LazyView finish s j k := by
  constructor
  · intro i c
    have stored := view.basis i c
    rw [basisSlot_work] at stored ⊢
    exact (shadow_of_frame (frame _ (by have := i.isLt; have := c.isLt; omega))).trans stored
  · have stored := view.pivot
    rw [coefficientSlot_work] at stored ⊢
    exact stored.frame (frame _ (by have := k.isLt; have := j.isLt; omega))
  · intro index
    have stored := view.determinants index
    rw [determinantSlot_work] at stored ⊢
    exact stored.frame (frame _ (by have := index.isLt; omega))

theorem listAfter_congr (a b : State) (j R : Nat) (q : Int)
    (same : ∀ off, off < 4096 → b.getMem (Lazy.listAddr off) = a.getMem (Lazy.listAddr off)) :
    ∀ off, off < 4096 → listAfter b j R q off = listAfter a j R q off := by
  intro off ho
  unfold listAfter
  split
  · exact same off ho
  · repeat' split
    all_goals first | rfl | exact same off ho

instance columnReduces_decidable {n m : Nat} (s : LLLState n m) (j k : Fin n) :
    Decidable (columnReduces s j k) := by
  unfold columnReduces; infer_instance

structure ReduceColumnResult {n : Nat} (start finish : State)
    (s : LLLState n n) (j k : Fin n) (hjk : j.val < k.val) (R : Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*288)
  basis : ShadowStored finish (s.sizeReduceColumn j k hjk).b
  pivot : StoresInt finish (coefficientSlot k.val j.val) (((s.sizeReduceColumn j k hjk).ν.getRow k).get j)
  registers : ColumnRegisters start finish
  memory : ColumnMemory start finish k.val j.val
  lower : ∀ col, col < j.val → SlotMemoryEq start finish (workSlot (64 + 8 * k.val + col))
  list : ∀ off, off < 4096 → finish.getMem (Lazy.listAddr off) =
    if columnReduces s j k then listAfter start j.val R (columnQuotient s j k) off
    else start.getMem (Lazy.listAddr off)

private theorem grow_bound {a p q : Nat} (bound : a ≤ 2^p) (le : p ≤ q) :
    a ≤ 2^q := bound.trans (Nat.pow_le_pow_right (by decide) le)

theorem run_reducingColumnBody {n : Nat} (state : State) (s : LLLState n n)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8) (R : Nat) (hR : R < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*1893))
    (r3 : state.getReg .x3 = state.getMem (workSlot 256 + 8))
    (r4 : state.getReg .x4 = state.getMem (workSlot (192 + (j.val+1)) + 8))
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + (j.val+1)))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j.val)
    (before : LazyView state s j k) (bounds : ColumnBounds s j k)
    (doubleStored : StoresInt state (workSlot 256) (2*(s.ν.getRow k).get j))
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (mR : j.val ≠ 0 → state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionDivisionBudget k.val (j.val+1) + reductionRowBudget j.val + reductionQuotientPrepBudget k.val (j.val+1) ∧
      (¬columnReduces s j k → cycles ≤ reductionDivisionBudget k.val (j.val+1)) ∧
      ReduceColumnResult state finish s j k hjk R := by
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
  have doubleBound : (2*a).natAbs ≤ 2^(reductionCoefficientBits k.val (j.val+1)+1) := by
    simpa only [Nat.add_comm 1] using
      mul_abs_pow_bound 2 a 1 (reductionCoefficientBits k.val (j.val+1)) (by decide) bounds.pivot
  have numeratorBound : (2*a+(d:Int)).natAbs ≤ 2 ^ reductionDividendBits k.val (j.val+1) := by
    unfold reductionDividendBits
    apply add_abs_pow_bound _ _ (reductionCoefficientBits k.val (j.val+1) + 1)
    · simpa only [Nat.add_comm 1] using
        mul_abs_pow_bound 2 a 1 (reductionCoefficientBits k.val (j.val+1)) (by decide) bounds.pivot
    · exact grow_bound dBound (by unfold reductionCoefficientBits; omega)
  have kb : k.val < 8 := by have := k.isLt; omega
  have pivotIn : StoresInt state (workSlot (64 + 8 * k.val + j.val)) a := by
    have := before.pivot
    simpa only [coefficientSlot_work] using this
  obtain ⟨quotientEnd,quotientSteps,quotientCycles,quotientRun,quotientCost,quotientResult⟩ :=
    run_nearestQuotient state (j.val+1) k.val k.val j.val a d kb hjk rfl rk rj pivotIn
      pc r3 r4 r10 r11 (by have := j.isLt; omega) (by have := k.isLt; omega)
      doubleStored (by simpa only [determinantSlot_work] using before.determinants ⟨j.val+1,by omega⟩)
      oneStored doubleBound numeratorBound bounds.quotient dBound bounds.positive sp
  have lowFrame : ∀ index, index < 256 → index ≠ 64 + 8 * k.val + j.val →
      SlotMemoryEq state quotientEnd (workSlot index) := by
    intro index hi ne
    apply quotientResult.effect.memory index (by omega)
    simp; omega
  have listFrame : ∀ off, off < 4096 → quotientEnd.getMem (Lazy.listAddr off) = state.getMem (Lazy.listAddr off) :=
    fun off ho => quotientResult.effect.memory 270 (by decide) (by simp; omega) off ho
  have quotMem : ColumnMemory state quotientEnd k.val j.val := by
    intro index inside outside
    apply quotientResult.effect.memory index inside
    have last := outside.2.2 j.val (le_refl _)
    simp only [reduceRowWork, ite_true] at last
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    rcases outside.1 with h|h <;> exact ⟨by omega,by omega,by omega,by omega,by omega,last⟩
  have quotLower : ∀ col, col < j.val → SlotMemoryEq state quotientEnd (workSlot (64 + 8 * k.val + col)) :=
    fun col hc => lowFrame _ (by have := j.isLt; omega) (by omega)
  have qRegs := quotientResult.effect.main
  by_cases reduce : columnReduces s j k
  swap
  · have qz : LLLState.nearestQuotient a d = 0 := not_not.mp reduce
    rw [if_pos qz] at quotientCost
    refine ⟨quotientEnd,quotientSteps,quotientCycles,quotientRun,
      by unfold reductionQuotientPrepBudget at quotientCost; omega,
      fun _ => by unfold reductionQuotientPrepBudget at quotientCost; omega,?_,?_,?_,qRegs.column,quotMem,
      quotLower,?_⟩
    · have p := quotientResult.pc
      rw [if_pos qz] at p
      exact p
    · rw [column_noop s j k hjk reduce]
      intro i c
      have stored := before.basis i c
      rw [basisSlot_work] at stored ⊢
      exact (shadow_of_frame (lowFrame _ (by have := i.isLt; have := c.isLt; omega)
        (by have := i.isLt; have := c.isLt; omega))).trans stored
    · rw [column_noop s j k hjk reduce]
      have := pivotIn.frame (quotientResult.noop qz)
      simpa only [coefficientSlot_work] using this
    · intro off ho; rw [if_neg reduce]; exact listFrame off ho
  have qnz : LLLState.nearestQuotient a d ≠ 0 := reduce
  rw [if_neg qnz] at quotientCost
  have quotientPc : quotientEnd.pc = BitVec.ofNat 64 (4096+4*1988) := by
    have p := quotientResult.pc
    rw [if_neg qnz] at p
    exact p
  have jn := j.isLt
  have kn := k.isLt
  have sourceBasis : ∀ col, col < n →
      quotientEnd.getMem (basisSlot j.val col) = BitVec.ofInt 64 (rowValue s.b j col) := by
    intro col hc
    have stored := before.basis j ⟨col,hc⟩
    rw [basisSlot_work] at stored ⊢
    have := (shadow_of_frame (lowFrame _ (by omega) (by omega))).trans stored
    simpa only [rowValue,hc,dif_pos] using this
  have targetBasis : ∀ col, col < n →
      quotientEnd.getMem (basisSlot k.val col) = BitVec.ofInt 64 (rowValue s.b k col) := by
    intro col hc
    have stored := before.basis k ⟨col,hc⟩
    rw [basisSlot_work] at stored ⊢
    have := (shadow_of_frame (lowFrame _ (by omega) (by omega))).trans stored
    simpa only [rowValue,hc,dif_pos] using this
  have pivotOut : StoresInt quotientEnd (coefficientSlot k.val j.val) (a - q * d) := by
    rw [coefficientSlot_work]
    exact quotientResult.pivotStored qnz
  obtain ⟨finish,rowSteps,rowCycles,rowRun,rowCost,rowResult⟩ :=
    run_reduceRows quotientEnd n k.val j.val q d a
      (rowValue s.b j) (rowValue s.b k) R
      quotientPc
      ((qRegs .x18 (by simp [MainRegister])).trans rn)
      ((qRegs .x19 (by simp [MainRegister])).trans rk)
      ((qRegs .x20 (by simp [MainRegister])).trans rj)
      (by have := k.isLt; omega) nle k.isLt hjk
      (quotientResult.stored qnz) qnz pivotOut
      sourceBasis targetBasis qBound hR
      (fun h => by rw [← Lazy.listAddr_zero, listFrame 0 (by decide), Lazy.listAddr_zero]; exact mR h)
  refine ⟨finish,quotientSteps+rowSteps,quotientCycles+rowCycles,
    quotientRun.thenDo rowRun,by unfold reductionRowBudget; omega,fun no => absurd reduce no,rowResult.pc,?_,?_,
    qRegs.column.trans rowResult.registers.column, quotMem.trans rowResult.memory,
    fun col hc => (quotLower col hc).trans (rowResult.lower col hc), ?_⟩
  · intro row col
    rw [column_basis s j k hjk reduce]
    by_cases same : row = k
    · subst row
      simpa only [ite_true,rowValue_fin] using rowResult.basis col.val col.isLt
    · rw [if_neg same]
      have stored := before.basis row col
      rw [basisSlot_work] at stored ⊢
      refine (shadow_of_frame ((quotMem.trans rowResult.memory) _
        (by have := row.isLt; have := col.isLt; omega) ?_)).trans stored
      exact columnOutside_basis k.val j.val row.val col.val
        (by have := row.isLt; omega) (by have := col.isLt; omega)
        (by intro equality; exact same (Fin.ext equality))
  · rw [column_coefficients s j k hjk reduce, if_neg (by simp), if_pos rfl]
    exact rowResult.pivot
  · intro off ho
    rw [if_pos reduce, rowResult.list off ho]
    exact listAfter_congr state quotientEnd j.val R q listFrame off ho

theorem run_reduceColumn {n : Nat} (state : State) (s : LLLState n n)
    (j k : Fin n) (hjk : j.val < k.val) (nle : n ≤ 8) (R : Nat) (hR : R < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*2194))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j.val)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j.val+1))
    (before : LazyView state s j k) (bounds : ColumnBounds s j k)
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (mR : j.val ≠ 0 → state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ reductionProbeBudget k.val (j.val+1) + reductionDivisionBudget k.val (j.val+1) +
        reductionRowBudget j.val + reductionQuotientPrepBudget k.val (j.val+1) ∧
      (¬columnReduces s j k → cycles ≤ reductionProbeBudget k.val (j.val+1) + reductionDivisionBudget k.val (j.val+1)) ∧
      ReduceColumnResult state finish s j k hjk R := by
  obtain ⟨probeEnd,probeSteps,probeCycles,probeRun,probeCost,probeResult⟩ :=
    run_probe state k.val j.val ((s.ν.getRow k).get j)
      (s.d.get ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩) pc rk rj rnext
      (by have := k.isLt; omega) (by have := j.isLt; omega)
      before.pivot
      (before.determinants ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩)
      bounds.pivot bounds.determinant sp
  have probeRegs : ColumnRegisters state probeEnd := probeResult.effect.main.column
  have probeMemory : ColumnMemory state probeEnd k.val j.val :=
    probeResult.effect.columnMemory k.val j.val
      (by intro index hi; simp only [List.mem_singleton] at hi; subst index; omega)
  have probeFrame : ∀ index, index < 288 → index ≠ 256 → SlotMemoryEq state probeEnd (workSlot index) :=
    fun index hi hn => probeResult.effect.memory index hi (by simp; omega)
  have probeView := before.workFrame nle (fun index hi => probeFrame index (by omega) (by omega))
  have probeOne := probeResult.effect.frame 282 (by decide) (by simp) oneStored
  obtain ⟨finish,bodySteps,bodyCycles,bodyRun,bodyCost,bodyNoop,bodyResult⟩ :=
    run_reducingColumnBody probeEnd s j k hjk nle R hR probeResult.pc probeResult.x3 probeResult.x4
      probeResult.x10 probeResult.x11
      ((probeRegs .x18 (by simp [MainRegister]) (by decide) (by decide)).trans rn)
      ((probeRegs .x19 (by simp [MainRegister]) (by decide) (by decide)).trans rk)
      ((probeRegs .x20 (by simp [MainRegister]) (by decide) (by decide)).trans rj)
      probeView bounds probeResult.doubled probeOne
      ((probeRegs .x2 (by simp [MainRegister]) (by decide) (by decide)).trans sp)
      (fun h => (probeFrame 270 (by decide) (by decide) 0 (by decide)).trans (by simpa [wordAddress] using mR h))
  have probeList : ∀ off, off < 4096 → probeEnd.getMem (Lazy.listAddr off) = state.getMem (Lazy.listAddr off) :=
    fun off ho => probeFrame 270 (by decide) (by decide) off ho
  refine ⟨finish,probeSteps+bodySteps,probeCycles+bodyCycles,
    probeRun.thenDo bodyRun,by omega,
    (fun no => by have := bodyNoop no; omega),bodyResult.pc,bodyResult.basis,bodyResult.pivot,
    probeRegs.trans bodyResult.registers, probeMemory.trans bodyResult.memory,
    fun col hc => (probeFrame _ (by have := k.isLt; omega) (by have := k.isLt; omega)).trans (bodyResult.lower col hc),
    ?_⟩
  intro off ho
  rw [bodyResult.list off ho]
  split
  · exact listAfter_congr state probeEnd j.val R _ probeList off ho
  · exact probeList off ho

end HermiteSVP.RiscvCandidate.MainExecution
