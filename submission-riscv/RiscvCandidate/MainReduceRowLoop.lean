import RiscvCandidate.MainReduceRowControl

/-! Bounded concrete size-reduction loops for a basis row or a coefficient prefix. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem reduceRowWork_ne (coefficients : Bool) (row col otherRow otherCol : Nat)
    (hc : col < 8) (ho : otherCol < 8)
    (different : row ≠ otherRow ∨ col ≠ otherCol) :
    reduceRowWork coefficients row col ≠ reduceRowWork coefficients otherRow otherCol := by
  unfold reduceRowWork
  rcases different with different | different <;> omega

def RowMemory (start finish : State) (coefficients : Bool) (k limit : Nat) : Prop :=
  ∀ index, index < 288 → index ≠ 259 → index ≠ 260 →
    (∀ col, col < limit → index ≠ reduceRowWork coefficients k col) →
    SlotMemoryEq start finish (workSlot index)
def RowRegisters (start finish : State) : Prop :=
  ∀ reg, MainRegister reg → reg ≠ .x21 → finish.getReg reg = start.getReg reg
structure ReduceRowProgress (start finish : State) (coefficients : Bool) (k j limit count : Nat)
    (quotient : Int) (source target : Nat → Int) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * (if count < limit then
    reduceRowIndex coefficients .multiply else reduceRowTailIndex coefficients+2))
  counter : finish.getReg .x21 = BitVec.ofNat 64 count
  quotientStored : StoresInt finish (temporarySlot 16) quotient
  sourceStored : ∀ col, col < limit → StoresInt finish (reduceRowSlot coefficients j col) (source col)
  targetStored : ∀ col, col < limit → StoresInt finish (reduceRowSlot coefficients k col)
    (if col < count then target col-quotient*source col else target col)
  registers : RowRegisters start finish
  memory : RowMemory start finish coefficients k limit

theorem reduceRowProgress_zero (coefficients : Bool) (state : State) (k j limit : Nat)
    (quotient : Int) (source target : Nat → Int) (positive : 0 < limit)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * reduceRowIndex coefficients .multiply))
    (counter : state.getReg .x21 = 0#64)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : ∀ col, col < limit → StoresInt state (reduceRowSlot coefficients j col) (source col))
    (targetStored : ∀ col, col < limit → StoresInt state (reduceRowSlot coefficients k col) (target col)) :
    ReduceRowProgress state state coefficients k j limit 0 quotient source target := by
  refine ⟨by simpa only [positive,ite_true] using pc,counter,qStored,sourceStored,?_,?_,?_⟩
  · intro col inside
    simpa using targetStored col inside
  · intro reg _ _; rfl
  · intro index _ _ _ _; exact SlotMemoryEq.refl _ _

theorem reduceRowProgress_step (coefficients : Bool) (start current : State)
    (k j limit count : Nat) (quotient : Int) (source target : Nat → Int)
    (progress : ReduceRowProgress start current coefficients k j limit count quotient source target)
    (before : count < limit) (limitBound : limit ≤ 8) (hk : k < 8) (hj : j < 8)
    (different : j ≠ k)
    (rk : start.getReg .x19 = BitVec.ofNat 64 k)
    (rj : start.getReg .x20 = BitVec.ofNat 64 j)
    (limitReg : start.getReg (reduceRowLimitReg coefficients) = BitVec.ofNat 64 limit)
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceBound : ∀ col, col < limit → (source col).natAbs ≤ 2^coordinateSourceBits coefficients col)
    (targetBound : ∀ col, col < limit → (target col).natAbs ≤ 2^coordinateUpdateBits coefficients col)
    (productBound : ∀ col, col < limit → (quotient*source col).natAbs ≤ 2^coordinateUpdateBits coefficients col)
    (sp : start.getReg .x2 = BitVec.ofNat 64 Program.stackTop) (live : coefficients = true) :
    ∃ finish steps cycles, Runs Program.image current finish steps cycles ∧ cycles ≤ coordinateCycleBudget coefficients count + 2 ∧
      ReduceRowProgress start finish coefficients k j limit (count+1) quotient source target := by
  have currentPc : current.pc = BitVec.ofNat 64 (4096+4*reduceRowIndex coefficients .multiply) := by
    simpa only [before,ite_true] using progress.pc
  have currentK := (progress.registers .x19 (by simp [MainRegister]) (by decide)).trans rk
  have currentJ := (progress.registers .x20 (by simp [MainRegister]) (by decide)).trans rj
  have currentSp := (progress.registers .x2 (by simp [MainRegister]) (by decide)).trans sp
  have currentTarget : StoresInt current (reduceRowSlot coefficients k count) (target count) := by
    simpa using progress.targetStored count before
  obtain ⟨updated,steps,cycles,run,cost,result⟩ := run_reduceCoordinate coefficients current k j count
    quotient (source count) (target count) currentPc currentK currentJ progress.counter
    hk hj (by omega) different progress.quotientStored (progress.sourceStored count before) currentTarget
    qBound (sourceBound count before) (targetBound count before) live
  have updatedPc : updated.pc = BitVec.ofNat 64 (4096+4*reduceRowTailIndex coefficients) := by
    cases coefficients <;> simpa only [reduceRowIndex,reduceRowTailIndex,Bool.false_eq_true,↓reduceIte] using result.pc
  have updatedCounter := (result.effect.main .x21 (by simp [MainRegister])).trans progress.counter
  have limitMain : MainRegister (reduceRowLimitReg coefficients) := by
    cases coefficients <;> simp [reduceRowLimitReg,MainRegister]
  have limitNotCounter : reduceRowLimitReg coefficients ≠ .x21 := by cases coefficients <;> decide
  have updatedLimit := (result.effect.main _ limitMain).trans
    ((progress.registers _ limitMain limitNotCounter).trans limitReg)
  have tail := reduceRowTail_fields coefficients updated count limit updatedPc updatedCounter updatedLimit
    (by omega) limitBound
  let finish := reduceRowTail coefficients updated
  have memoryTail (index : Nat) : SlotMemoryEq updated finish (workSlot index) :=
    fun _ _ => tail.2.2.1 _
  have carryStore (index : Nat) (value : Int) (stored : StoresInt updated (workSlot index) value) :
      StoresInt finish (workSlot index) value := stored.frame (memoryTail index)
  have indexBound (row col : Nat) (hr : row < 8) (hc : col < limit) :
      reduceRowWork coefficients row col < 128 := reduceRowWork_lt coefficients row col hr (by omega)
  refine ⟨finish,steps+2,cycles+2,run.thenDo (run_reduceRowTail coefficients updated updatedPc),by omega,?_⟩
  refine ⟨tail.1,tail.2.1,?_,?_,?_,?_,?_⟩
  · have quotientOld : StoresInt current (workSlot 272) quotient := by
      simpa only [temporarySlot_work] using progress.quotientStored
    have quotientUpdated := result.effect.frame 272 (by decide)
      (by have bound:=indexBound k count hk before; simp; omega) quotientOld
    simpa only [temporarySlot_work] using carryStore 272 quotient quotientUpdated
  · intro col inside
    have sourceOld : StoresInt current (workSlot (reduceRowWork coefficients j col)) (source col) := by
      simpa only [reduceRowSlot_work] using progress.sourceStored col inside
    have apart := reduceRowWork_ne coefficients j col k count (by omega) (by omega) (Or.inl different)
    have sourceUpdated := result.effect.frame _ (by have := indexBound j col hj inside; omega)
      (by have := indexBound j col hj inside; simp; omega) sourceOld
    simpa only [reduceRowSlot_work] using carryStore _ _ sourceUpdated
  · intro col inside
    by_cases same : col = count
    · subst col
      have newStored : StoresInt updated (workSlot (reduceRowWork coefficients k count))
          (target count-quotient*source count) := by simpa only [reduceRowSlot_work] using result.stored
      simpa only [reduceRowSlot_work, Nat.lt_succ_self, ite_true] using carryStore _ _ newStored
    · have oldStored : StoresInt current (workSlot (reduceRowWork coefficients k col))
          (if col<count then target col-quotient*source col else target col) := by
        simpa only [reduceRowSlot_work] using progress.targetStored col inside
      have apart := reduceRowWork_ne coefficients k col k count (by omega) (by omega) (Or.inr same)
      have updatedStored := result.effect.frame _ (by have := indexBound k col hk inside; omega)
        (by have := indexBound k col hk inside; simp; omega) oldStored
      have compare : (col < count+1) = (col < count) := propext (by omega)
      simpa only [reduceRowSlot_work,compare] using carryStore _ _ updatedStored
  · intro reg main notCounter
    exact ((tail.2.2.2 reg notCounter).trans (result.effect.main reg main)).trans
      (progress.registers reg main notCounter)
  · intro index bound not3 not4 outside
    have updateFrame := result.effect.memory index bound
      (by have ne := outside count before; simp; tauto)
    exact ((progress.memory index bound not3 not4 outside).trans updateFrame).trans (memoryTail index)

theorem run_reduceRowPrefix (coefficients : Bool) (state : State) (k j limit count : Nat)
    (quotient : Int) (source target : Nat → Int)
    (positive : 0 < limit) (limitBound : limit ≤ 8) (within : count ≤ limit)
    (hk : k < 8) (hj : j < 8) (different : j ≠ k)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*reduceRowIndex coefficients .multiply))
    (counter : state.getReg .x21 = 0#64)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (limitReg : state.getReg (reduceRowLimitReg coefficients) = BitVec.ofNat 64 limit)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : ∀ col, col < limit → StoresInt state (reduceRowSlot coefficients j col) (source col))
    (targetStored : ∀ col, col < limit → StoresInt state (reduceRowSlot coefficients k col) (target col))
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceBound : ∀ col, col < limit → (source col).natAbs ≤ 2^coordinateSourceBits coefficients col)
    (targetBound : ∀ col, col < limit → (target col).natAbs ≤ 2^coordinateUpdateBits coefficients col)
    (productBound : ∀ col, col < limit → (quotient*source col).natAbs ≤ 2^coordinateUpdateBits coefficients col)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) (live : coefficients = true) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ rowPrefixCost coefficients count ∧
      ReduceRowProgress state finish coefficients k j limit count quotient source target := by
  induction count with
  | zero =>
    exact ⟨state,0,0,Runs.zero _ _,by omega,reduceRowProgress_zero coefficients state k j limit
      quotient source target positive pc counter qStored sourceStored targetStored⟩
  | succ count ih =>
    obtain ⟨current,steps,cycles,run,cost,progress⟩ := ih (by omega)
    obtain ⟨finish,moreSteps,moreCycles,nextRun,nextCost,nextProgress⟩ :=
      reduceRowProgress_step coefficients state current k j limit count quotient source target progress
        (by omega) limitBound hk hj different rk rj limitReg qBound sourceBound targetBound productBound sp live
    exact ⟨finish,steps+moreSteps,cycles+moreCycles,run.thenDo nextRun,by rw [rowPrefixCost]; omega,nextProgress⟩

end HermiteSVP.RiscvCandidate.MainExecution
