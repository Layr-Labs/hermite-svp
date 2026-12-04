import RiscvCandidate.MainEliminationRow
import RiscvCandidate.HexBareiss.Bareiss
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Elimination

/-- Rows before `cutoff` have received this pivot's fraction-free update. -/
def sweepPrefix {n : Nat} (values : Fin n→Fin n→Int) (k : Fin n) (previous : Int)
    (cutoff : Nat) : Fin n→Fin n→Int :=
  fun i j=>if k.val< i.val ∧ i.val<cutoff then
    if j=k then 0 else if k.val< j.val then rowFormula values k i j previous else values i j
  else values i j

theorem sweepPrefix_start {n : Nat} (values : Fin n→Fin n→Int) (k : Fin n) (previous : Int) :
    sweepPrefix values k previous (k.val+1)=values := by
  funext i j
  have outside : ¬(k.val < i.val ∧ i.val < k.val+1) := by omega
  simp only [sweepPrefix,outside,ite_false]

@[simp] theorem sweepPrefix_pivot {n : Nat} (values : Fin n→Fin n→Int) (k j : Fin n)
    (previous : Int) (cutoff : Nat) : sweepPrefix values k previous cutoff k j=values k j := by
  simp [sweepPrefix]

@[simp] theorem sweepPrefix_current {n : Nat} (values : Fin n→Fin n→Int) (k row j : Fin n)
    (previous : Int) : sweepPrefix values k previous row.val row j=values row j := by
  simp [sweepPrefix]

theorem sweepPrefix_rowBound {n : Nat} (values : Fin n→Fin n→Int) (k row : Fin n)
    (previous : Int) (bounds : LiveBound values k) (after : k.val<row.val) :
    RowBound (sweepPrefix values k previous row.val) k row := by
  intro j hj
  simpa only [sweepPrefix_pivot,sweepPrefix_current] using
    (bounds.row (by omega) j hj)

theorem rowFormula_sweepPrefix {n : Nat} (values : Fin n→Fin n→Int) (k row col : Fin n)
    (previous : Int) :
    rowFormula (sweepPrefix values k previous row.val) k row col previous=
      rowFormula values k row col previous := by
  simp only [rowFormula,sweepPrefix_pivot,sweepPrefix_current]

theorem completedRow_sweepPrefix {n : Nat} (values : Fin n→Fin n→Int) (k row : Fin n)
    (previous : Int) (after : k.val<row.val) :
    completedRow (sweepPrefix values k previous row.val) k row previous=
      sweepPrefix values k previous (row.val+1) := by
  funext i j
  simp only [completedRow,cellUpdate,rowPrefix,rowFormula_sweepPrefix]
  by_cases rowEq : i=row
  · subst i
    by_cases colEq : j=k
    · subst j
      simp [sweepPrefix,after]
    · by_cases right : k.val< j.val
      · simp [sweepPrefix,colEq,right,after,j.isLt]
      · simp [sweepPrefix,colEq,right,after]
  · have valueNe : i.val≠row.val := by intro equal;exact rowEq (Fin.ext equal)
    have before : i.val<row.val+1↔i.val<row.val := by omega
    simp [rowEq,sweepPrefix,before]

/-- The full sweep agrees entry by entry with the executable Bareiss step. -/
theorem sweepPrefix_final {n : Nat} (matrix : Hex.Matrix Int n n) (k : Fin n) (previous : Int) :
    sweepPrefix (fun (i j : Fin n)=>matrix[i][j]) k previous n=
      fun i j=>(Hex.Matrix.stepMatrix matrix k.val matrix[k][k] previous)[i][j] := by
  funext i j
  by_cases below : k.val< i.val
  · by_cases colEq : j=k
    · subst j
      simp only [sweepPrefix,below,i.isLt,and_self,ite_true]
      exact (Hex.Matrix.stepMatrix_pivot_col_below matrix k.val matrix[k][k] previous i k below rfl).symm
    · by_cases right : k.val< j.val
      · have update:=Hex.Matrix.stepMatrix_update_eq matrix k.val matrix[k][k] previous i j below right
        simpa [sweepPrefix,below,i.isLt,colEq,right,rowFormula,Hex.Matrix.exactDiv,
          HexArith.Int.exactDiv] using update.symm
      · have unchanged:=Hex.Matrix.stepMatrix_eq_of_not_update matrix k.val matrix[k][k] previous i j
          (by omega) (by intro bad;exact colEq (Fin.ext bad.2))
        simpa [sweepPrefix,below,i.isLt,colEq,right] using unchanged.symm
  · have unchanged:=Hex.Matrix.stepMatrix_eq_of_not_update matrix k.val matrix[k][k] previous i j
      (by omega) (by omega)
    simpa [sweepPrefix,below] using unchanged.symm

/-- Exactly the Gram workspace and six arithmetic temporaries may be changed. -/
def sweepWrites : List Nat := (List.range 64).map (fun index=>128+index)++[256,257,258,259,280,281]

theorem sweepWrites_mem (index : Nat) :
    index∈sweepWrites↔(128≤ index ∧ index<192) ∨ index∈[256,257,258,259,280,281] := by
  simp only [sweepWrites,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨offset,bound,rfl⟩|temporary)
    · left;omega
    · right;exact temporary
  · rintro (⟨lo,hi⟩|temporary)
    · left;exact ⟨index-128,by omega,by omega⟩
    · right;exact temporary

theorem rowWrites_subset_sweep (n row : Nat) (hn : n≤8) (hr : row<8) :
    ∀ index∈rowWrites n row,index∈sweepWrites := by
  intro index member
  rw [sweepWrites_mem]
  rcases List.mem_append.mp member with temporary | matrix
  · exact Or.inr temporary
  · obtain ⟨col,inside,rfl⟩:=List.mem_map.mp matrix
    have hc:=List.mem_range.mp inside
    have bound:=gramIndex_bound row col hr (by omega)
    left;unfold gramIndex at *;omega

private theorem sweep_join {a b c : State}
    (first : LoopEffect a b [.x20,.x21] sweepWrites)
    (second : LoopEffect b c [.x20,.x21] sweepWrites) :
    LoopEffect a c [.x20,.x21] sweepWrites := by
  apply (first.trans second).weaken
  · intro reg member;simpa only [List.mem_append,or_self] using member
  · intro index member;simpa using member

structure SweepResult {n : Nat} (start finish : State) (values : Fin n→Fin n→Int)
    (k : Fin n) (previous : Int) : Prop where
  pc : finish.pc=BitVec.ofNat 64 (4096+4*167)
  rowCounter : finish.getReg .x20=BitVec.ofNat 64 n
  stored : GramValuesStored finish (sweepPrefix values k previous n)
  previousStored : StoresInt finish (workSlot (determinantIndex k.val)) previous
  oneStored : StoresInt finish (workSlot 282) 1
  effect : LoopEffect start finish [.x20,.x21] sweepWrites

/-- All unfinished rows execute using bounds on the original pivot and current
rows. Completed rows need no new arithmetic bound to continue the sweep. -/
theorem run_sweepLoop {n : Nat} (hn : n≤8) (values : Fin n→Fin n→Int)
    (k : Fin n) (previous : Int) (bounds : LiveBound values k)
    (previousBound : previous.natAbs≤2^cellDivisorBits k.val) (positive : 0<previous)
    (remaining : Nat) (state : State) (row : Nat) (total : row+remaining=n) (after : k.val<row)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if row<n then 115 else 167)))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (kreg : state.getReg .x19=BitVec.ofNat 64 k.val)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 row)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (stored : GramValuesStored state (sweepPrefix values k previous row))
    (previousStored : StoresInt state (workSlot (determinantIndex k.val)) previous)
    (oneStored : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles≤((cellCycleBudget k.val+2)*(n-(k.val+1))+12)*remaining ∧ SweepResult state finish values k previous := by
  induction remaining generalizing state row with
  | zero =>
    have equal : row=n := by omega
    subst row
    refine ⟨state,0,0,Runs.zero _ _,by simp,⟨?_,rowreg,stored,previousStored,oneStored,?_⟩⟩
    · simpa using pc
    · exact (LoopEffect.refl state).weaken (by simp) (by simp)
  | succ remaining ih =>
    have inside : row<n := by omega
    let i : Fin n:=⟨row,inside⟩
    obtain ⟨next,t0,c0,firstRun,firstCost,result⟩:=run_sweepRow hn
      (sweepPrefix values k previous row) k i after previous
      (sweepPrefix_rowBound values k i previous bounds after) previousBound positive state
      (by simpa [inside] using pc) dimension kreg rowreg sp stored previousStored oneStored
    have nextGrid : GramValuesStored next (sweepPrefix values k previous (row+1)) := by
      change GramValuesStored next (sweepPrefix values k previous (i.val+1))
      rw [← completedRow_sweepPrefix values k i previous after]
      exact result.stored
    have toNext : LoopEffect state next [.x20,.x21] sweepWrites :=
      result.effect.weaken (fun _ member=>member) (rowWrites_subset_sweep n row hn (by omega))
    obtain ⟨finish,t1,c1,restRun,restCost,last⟩:=ih next (row+1) (by omega) (by omega) result.pc
      ((toNext.main .x18 (by simp [MainRegister]) (by simp)).trans dimension)
      ((toNext.main .x19 (by simp [MainRegister]) (by simp)).trans kreg)
      result.rowCounter ((toNext.main .x2 (by simp [MainRegister]) (by simp)).trans sp)
      nextGrid result.previousStored result.oneStored
    refine ⟨finish,t0+t1,c0+c1,firstRun.thenDo restRun,?_,
      ⟨last.pc,last.rowCounter,last.stored,last.previousStored,last.oneStored,sweep_join toNext last.effect⟩⟩
    rw [Nat.mul_succ]
    omega

/-- The complete concrete sweep, from its first remaining row to PC167. -/
theorem run_sweep {n : Nat} (hn : n≤8) (values : Fin n→Fin n→Int)
    (k : Fin n) (hasRows : k.val+1<n) (previous : Int) (bounds : LiveBound values k)
    (previousBound : previous.natAbs≤2^cellDivisorBits k.val) (positive : 0<previous)
    (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*115))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (kreg : state.getReg .x19=BitVec.ofNat 64 k.val)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 (k.val+1))
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (stored : GramValuesStored state values)
    (previousStored : StoresInt state (workSlot (determinantIndex k.val)) previous)
    (oneStored : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles≤((cellCycleBudget k.val+2)*(n-(k.val+1))+12)*(n-(k.val+1)) ∧ SweepResult state finish values k previous := by
  exact run_sweepLoop hn values k previous bounds previousBound positive (n-(k.val+1)) state (k.val+1)
    (by omega) (by omega) (by simpa [hasRows] using pc) dimension kreg rowreg sp
    (by simpa only [sweepPrefix_start] using stored) previousStored oneStored


theorem gramStored_iff_values {n : Nat} (state : State) (matrix : Hex.Matrix Int n n) :
    GramStored state matrix↔GramValuesStored state (fun (i j : Fin n)=>matrix[i][j]) := by
  constructor <;> intro stored i j
  · simpa only [gramSlot_index,← Hex.Matrix.getElem_pair_eq_get,Hex.Matrix.getElem_pair_eq_nested] using stored i j
  · simpa only [gramSlot_index,← Hex.Matrix.getElem_pair_eq_get,Hex.Matrix.getElem_pair_eq_nested] using stored i j

/-- The machine result stores the exact next Bareiss matrix. -/
theorem SweepResult.gram {n : Nat} {start finish : State} {matrix : Hex.Matrix Int n n}
    {k : Fin n} {previous : Int}
    (result : SweepResult start finish (fun (i j : Fin n)=>matrix[i][j]) k previous) :
    GramStored finish (Hex.Matrix.stepMatrix matrix k.val matrix[k][k] previous) := by
  apply (gramStored_iff_values _ _).mpr
  rw [← sweepPrefix_final matrix k previous]
  exact result.stored

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
