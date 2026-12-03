import RiscvCandidate.MainReduceColumn
import RiscvCandidate.ReductionDividendBounds

/-! The complete descending-column loop, refined to native size reduction. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def reductionFold {n : Nat} (k : Fin n) (count : Nat) (inside : count ≤ k.val)
    (state : LLLState n n) : LLLState n n :=
  Fin.foldr count (fun j current =>
    reduceColumn k current ⟨j.val,Nat.lt_of_lt_of_le j.isLt inside⟩) state

theorem reductionFold_succ {n : Nat} (k : Fin n) (count : Nat)
    (inside : count+1 ≤ k.val) (state : LLLState n n) :
    reductionFold k (count+1) inside state =
      reductionFold k count (by omega) (reduceColumn k state ⟨count,by omega⟩) := by
  unfold reductionFold
  rw [Fin.foldr_succ_last]
  rfl

theorem reductionFold_all {n : Nat} (k : Fin n) (state : LLLState n n) :
    reductionFold k k.val (by omega) state = state.sizeReduce k.val := by
  unfold reductionFold LLLState.sizeReduce
  rw [dif_pos k.isLt]
  rfl

theorem ColumnMemory.widen {a b : State} {k j upper : Nat}
    (memory : ColumnMemory a b k j) (le : j ≤ upper) : ColumnMemory a b k upper := by
  intro index hi outside
  exact memory index hi ⟨outside.1,outside.2.1,fun col hc => outside.2.2 col (by omega)⟩

def SweepRegisters (start finish : State) : Prop :=
  ∀ reg, MainRegister reg → reg ≠ .x20 → reg ≠ .x21 → reg ≠ .x24 →
    finish.getReg reg = start.getReg reg
theorem SweepRegisters.trans {a b c : State}
    (ab : SweepRegisters a b) (bc : SweepRegisters b c) : SweepRegisters a c :=
  fun reg h n20 n21 n24 => (bc reg h n20 n21 n24).trans (ab reg h n20 n21 n24)
theorem ColumnRegisters.sweep {a b : State} (registers : ColumnRegisters a b) : SweepRegisters a b :=
  fun reg h _ n21 n24 => registers reg h n21 n24

def PrefixBounds {n : Nat} (initial : LLLState n n) (k : Fin n) : Prop :=
  ∀ (visited : List (Fin k.val)) (j : Fin k.val), visited.length+j.val+1 ≤ k.val →
    ColumnBounds (visited.foldl (reduceColumn k) initial)
      ⟨j.val,Nat.lt_trans j.isLt k.isLt⟩ k

structure ReduceSweepResult {n : Nat} (start finish : State) (native : LLLState n n)
    (k : Fin n) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*291)
  native : NativeStored finish native
  counter : finish.getReg .x20 = 0#64
  registers : SweepRegisters start finish
  memory : ColumnMemory start finish k.val 7

private theorem counter_zero (index : Nat) (inside : index < 8) :
    (BitVec.ofNat 64 index = 0#64) ↔ index = 0 := by
  constructor
  · intro eq
    have value := congrArg BitVec.toNat eq
    change index % 2^64 = 0 at value
    rwa [Nat.mod_eq_of_lt (by omega)] at value
  · rintro rfl; rfl

theorem run_reduceRemaining {n : Nat} (initial : LLLState n n) (k : Fin n)
    (nle : n ≤ 8) (bounds : PrefixBounds initial k) (skip : Bool)
    (count : Nat) (state : State) (visited : List (Fin k.val))
    (positive : 0 < count) (inside : count ≤ k.val) (budget : visited.length+count ≤ k.val)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*176))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 (count-1))
    (before : NativeStored state (visited.foldl (reduceColumn k) initial))
    (already : skip = true → RowNoops (visited.foldl (reduceColumn k) initial) k)
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ pricedReductionSweep k.val count skip ∧
      ReduceSweepResult state finish
        (reductionFold k count inside (visited.foldl (reduceColumn k) initial)) k := by
  induction count generalizing state visited with
  | zero => omega
  | succ count ih =>
    let index : Fin k.val := ⟨count,by omega⟩
    let j : Fin n := ⟨count,Nat.lt_trans index.isLt k.isLt⟩
    let native := visited.foldl (reduceColumn k) initial
    have countBound : count < 8 := by have := k.isLt; omega
    have indexReg : state.getReg .x20 = BitVec.ofNat 64 count := by simpa using rj
    obtain ⟨columnEnd,columnSteps,columnCycles,columnRun,columnCost,noopCost,columnResult⟩ :=
      run_reduceColumn state native j k index.isLt nle pc rn rk indexReg before
        (bounds visited index (by change visited.length+count+1 ≤ k.val; omega)) oneStored sp
    change columnCycles ≤ reductionColumnCycleBudget k.val count - 3 at columnCost
    have columnPrice : columnCycles+3 ≤ pricedReductionColumn k.val count skip := by
      cases skip with
      | false =>
        simp only [pricedReductionColumn,Bool.false_eq_true,if_false]
        unfold reductionColumnCycleBudget at columnCost ⊢
        omega
      | true =>
        have cheap := noopCost (already rfl j index.isLt)
        change columnCycles ≤ reductionProbeBudget k.val (count+1) + reductionDivisionBudget k.val (count+1) + 1 at cheap
        simp only [pricedReductionColumn,if_true]
        omega
    have columnCounter := (columnResult.registers .x20 (by simp [MainRegister])
      (by decide) (by decide)).trans indexReg
    let tailEnd := columnTail columnEnd (decide (count=0))
    have tailFields := columnTail_fields columnEnd count columnResult.pc columnCounter countBound
    have tailRun := run_columnTail columnEnd (decide (count=0)) columnResult.pc
      (by rw [columnCounter,counter_zero count countBound]; simp)
    have tailFrame (address : BitVec 64) : SlotMemoryEq columnEnd tailEnd address :=
      fun _ _ => tailFields.2.2.2 _
    have tailNative : NativeStored tailEnd (reduceColumn k native index) :=
      columnResult.native.workFrame nle (fun _ _ => tailFrame _)
    have tailRegs : SweepRegisters state tailEnd := fun reg h n20 n21 n24 =>
      (tailFields.2.2.1 reg n20).trans (columnResult.registers reg h n21 n24)
    have tailMemory : ColumnMemory state tailEnd k.val 7 :=
      (columnResult.memory.widen (by omega)).trans (ColumnMemory.of_memory k.val 7 tailFields.2.2.2)
    by_cases empty : count = 0
    · subst count
      refine ⟨tailEnd,columnSteps+1,columnCycles+1,?_,by rw [pricedReductionSweep_succ]; omega,?_,?_,?_,tailRegs,tailMemory⟩
      · simpa only [tailEnd,decide_true,ite_true] using columnRun.thenDo tailRun
      · simpa only [tailEnd,decide_true,ite_true] using tailFields.1
      · rw [reductionFold_succ]
        exact tailNative
      · simpa [tailEnd] using tailFields.2.1
    · let nextVisited := visited ++ [index]
      have nextState : nextVisited.foldl (reduceColumn k) initial = reduceColumn k native index := by
        simp only [nextVisited,List.foldl_append,List.foldl_cons,List.foldl_nil,native]
      have nextStored : NativeStored tailEnd (nextVisited.foldl (reduceColumn k) initial) := by
        rwa [nextState]
      have nextOne := tailMemory.frame (by decide)
        (columnOutside_constant k.val 7 282 (by have := k.isLt; omega) (by decide) (by decide)) oneStored
      have nextAlready (enabled : skip = true) : RowNoops (nextVisited.foldl (reduceColumn k) initial) k := by
        rw [nextState]
        change RowNoops (native.sizeReduceColumn j k index.isLt) k
        rw [column_noop native j k index.isLt (already enabled j index.isLt)]
        exact already enabled
      obtain ⟨finish,restSteps,restCycles,restRun,restCost,restResult⟩ :=
        ih tailEnd nextVisited (by omega) (by omega)
          (by simp only [nextVisited,List.length_append,List.length_singleton]; omega)
          (by simpa only [tailEnd,empty,decide_false,ite_false] using tailFields.1)
          ((tailRegs .x18 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans rn)
          ((tailRegs .x19 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans rk)
          tailFields.2.1 nextStored nextAlready nextOne
          ((tailRegs .x2 (by simp [MainRegister]) (by decide) (by decide) (by decide)).trans sp)
      refine ⟨finish,columnSteps+3+restSteps,columnCycles+3+restCycles,?_,by rw [pricedReductionSweep_succ]; omega,
        restResult.pc,?_,restResult.counter,tailRegs.trans restResult.registers,
        tailMemory.trans restResult.memory⟩
      · have runTail : Runs Program.image columnEnd tailEnd 3 3 := by
          simpa only [tailEnd,empty,decide_false,Bool.false_eq_true,ite_false] using tailRun
        exact (columnRun.thenDo runTail).thenDo restRun
      · rw [reductionFold_succ]
        simpa only [nextState] using restResult.native

theorem native_prefixBounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n)
    (index : k.val = (nativeOuter basis hn fuel).index) : PrefixBounds (nativeOuter basis hn fuel).state k := by
  intro visited j length
  obtain ⟨ds,_active,_earlier⟩ := native_reduction_prefix_bounds hn nle basis fits independent fuel k visited (by have := k.isLt; omega)
  have pivot := native_reduction_scaled_bounds hn nle basis fits independent fuel k index visited (k.val-(j.val+1)) (by omega) (by have := k.isLt; omega) j
  have rows := native_reduction_tight_rows hn nle basis fits independent fuel k index visited (by omega) j
  exact ⟨rows.1,rows.2.1,rows.2.2.1,rows.2.2.2,pivot.1,pivot.2.1,(ds _).1,pivot.2.2⟩

theorem run_sizeReduce {n : Nat} (state : State) (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n) (kpos : 0 < k.val)
    (index : k.val = (nativeOuter basis hn fuel).index)
    (skip : Bool) (already : skip = true → RowNoops (nativeOuter basis hn fuel).state k)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*176))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (rj : state.getReg .x20 = BitVec.ofNat 64 (k.val-1))
    (before : NativeStored state (nativeOuter basis hn fuel).state)
    (oneStored : StoresInt state (workSlot 282) 1)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ pricedReductionSweep k.val k.val skip ∧
      ReduceSweepResult state finish ((nativeOuter basis hn fuel).state.sizeReduce k.val) k := by
  obtain ⟨finish,steps,cycles,run,cost,result⟩ :=
    run_reduceRemaining (nativeOuter basis hn fuel).state k nle
      (native_prefixBounds hn nle basis fits independent fuel k index)
      skip k.val state [] kpos (by omega) (by simp)
      pc rn rk rj before (by simpa using already) oneStored sp
  exact ⟨finish,steps,cycles,run,cost,
    by simpa only [List.foldl_nil,reductionFold_all] using result⟩

end HermiteSVP.RiscvCandidate.MainExecution
