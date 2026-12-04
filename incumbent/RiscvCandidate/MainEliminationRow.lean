import RiscvCandidate.MainEliminationCell
import RiscvCandidate.MainEliminationControl
import RiscvCandidate.ProgramFast
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Elimination

def rowFormula {n : Nat} (values : Fin n→Fin n→Int) (k row col : Fin n) (previous : Int) : Int :=
  (values k k*values row col-values row k*values k col)/previous

def rowPrefix {n : Nat} (values : Fin n→Fin n→Int) (k row : Fin n) (previous : Int)
    (cutoff : Nat) : Fin n→Fin n→Int :=
  fun i j=>if i=row ∧ k.val<j.val ∧ j.val<cutoff then rowFormula values k row j previous else values i j

def rowWrites (n row : Nat) : List Nat :=
  [256,257,258,259,280,281]++(List.range n).map (fun col=>gramIndex row col)

def LiveBound {n : Nat} (values : Fin n→Fin n→Int) (k : Fin n) : Prop :=
  ∀ i j : Fin n, k.val ≤ i.val → k.val ≤ j.val → (values i j).natAbs ≤ 2^cellOperandBits k.val

def RowBound {n : Nat} (values : Fin n→Fin n→Int) (k row : Fin n) : Prop :=
  ∀ j : Fin n,k.val ≤ j.val → (values k j).natAbs ≤ 2^cellOperandBits k.val ∧ (values row j).natAbs ≤ 2^cellOperandBits k.val

theorem LiveBound.row {n : Nat} {values : Fin n→Fin n→Int} {k row : Fin n}
    (bounds : LiveBound values k) (after : k.val ≤ row.val) : RowBound values k row := by
  intro j hj
  exact ⟨bounds k j (le_refl _) hj,bounds row j after hj⟩

theorem rowPrefix_next {n : Nat} (values : Fin n→Fin n→Int) (k row col : Fin n)
    (previous : Int) (greater : k.val<col.val) :
    cellUpdate (rowPrefix values k row previous col.val) row col (rowFormula values k row col previous)=
      rowPrefix values k row previous (col.val+1) := by
  funext i j
  simp only [cellUpdate,rowPrefix]
  by_cases rowEq : i=row
  · subst i
    by_cases colEq : j=col
    · subst j;simp [greater]
    · have valueNe : j.val≠col.val := by intro equal;exact colEq (Fin.ext equal)
      have before : j.val<col.val+1↔j.val<col.val := by omega
      simp [colEq,before]
  · simp [rowEq]

theorem rowPrefix_start {n : Nat} (values : Fin n→Fin n→Int) (k row : Fin n) (previous : Int) :
    rowPrefix values k row previous (k.val+1)=values := by
  funext i j
  simp only [rowPrefix]
  split_ifs with yes
  · omega
  · rfl

structure RowResult {n : Nat} (start finish : State) (values : Fin n→Fin n→Int)
    (k row : Fin n) (previous : Int) : Prop where
  pc : finish.pc=BitVec.ofNat 64 (4096+4*159)
  counter : finish.getReg .x21=BitVec.ofNat 64 n
  stored : GramValuesStored finish (rowPrefix values k row previous n)
  previousStored : StoresInt finish (workSlot (determinantIndex k.val)) previous
  oneStored : StoresInt finish (workSlot 282) 1
  effect : LoopEffect start finish [.x21] (rowWrites n row.val)

theorem rowWrites_split (n row : Nat) (hn : n≤8) (hr : row<8) (index : Nat)
    (member : index∈rowWrites n row) : index<192 ∨ index∈[256,257,258,259,280,281] := by
  rcases List.mem_append.mp member with temporary | matrix
  · exact Or.inr temporary
  · obtain ⟨col,inside,rfl⟩:=List.mem_map.mp matrix
    have colBound:=List.mem_range.mp inside
    exact Or.inl (gramIndex_bound row col hr (by omega))

theorem rowWrites_previous {n : Nat} (hn : n≤8) (k row : Fin n) :
    determinantIndex k.val∉rowWrites n row.val := by
  intro member
  rcases rowWrites_split n row.val hn (by omega) _ member with low | temporary
  · unfold determinantIndex at low;omega
  · simp only [List.mem_cons,List.not_mem_nil] at temporary
    unfold determinantIndex at temporary
    have hk := k.isLt
    rcases temporary with h|h|h|h|h|h|h <;> omega

theorem rowWrites_one {n : Nat} (hn : n≤8) (row : Fin n) : 282∉rowWrites n row.val := by
  intro member
  rcases rowWrites_split n row.val hn (by omega) _ member with low | temporary
  · omega
  · simp at temporary

theorem cellWrites_subset (n row col : Nat) (hc : col<n) :
    ∀ index∈[256,257,258,259,280,281,gramIndex row col],index∈rowWrites n row := by
  intro index member
  have parts : index∈[256,257,258,259,280,281] ∨ index=gramIndex row col := by simpa [or_assoc] using member
  rcases parts with temporary | rfl
  · exact List.mem_append_left _ temporary
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨col,List.mem_range.mpr hc,rfl⟩

private theorem loop_join {a b c : State} {regs : List Reg} {slots : List Nat}
    (first : LoopEffect a b regs slots) (second : LoopEffect b c regs slots) : LoopEffect a c regs slots := by
  apply (first.trans second).weaken
  · intro reg member;simpa using member
  · intro index member;simpa using member

/-- Execute all remaining columns in a single elimination row. The induction
tracks the original Gram entries through the already updated prefix. -/
theorem run_rowLoop {n : Nat} (hn : n≤8) (values : Fin n→Fin n→Int)
    (k row : Fin n) (hkr : k.val<row.val) (previous : Int)
    (bounds : RowBound values k row) (previousBound : previous.natAbs≤2^cellDivisorBits k.val) (positive : 0<previous)
    (remaining : Nat) (state : State) (col : Nat) (total : col+remaining=n) (hkc : k.val<col)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if col<n then 116 else 159)))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (kreg : state.getReg .x19=BitVec.ofNat 64 k.val)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 row.val)
    (colreg : state.getReg .x21=BitVec.ofNat 64 col)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (stored : GramValuesStored state (rowPrefix values k row previous col))
    (previousStored : StoresInt state (workSlot (determinantIndex k.val)) previous)
    (oneStored : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles≤(cellCycleBudget k.val+2)*remaining ∧
      RowResult state finish values k row previous := by
  induction remaining generalizing state col with
  | zero =>
    have equal : col=n := by omega
    subst col
    refine ⟨state,0,0,Runs.zero _ _,by simp,⟨?_,colreg,stored,previousStored,oneStored,?_⟩⟩
    · simpa using pc
    · exact (LoopEffect.refl state).weaken (by simp) (by simp)
  | succ remaining ih =>
    have inside : col<n := by omega
    let j : Fin n:=⟨col,inside⟩
    have kNeRow : k≠row := by intro equal;have same:=congrArg Fin.val equal;omega
    have gkk:=gramIndex_bound k.val k.val (by omega) (by omega)
    have grc:=gramIndex_bound row.val col (by omega) (by omega)
    have dInside : determinantIndex k.val<288 := by unfold determinantIndex;omega
    have aStored : StoresInt state (workSlot (gramIndex k.val k.val)) (values k k) := by
      simpa [rowPrefix] using stored k k
    have bStored : StoresInt state (workSlot (gramIndex row.val col)) (values row j) := by
      simpa [rowPrefix,j] using stored row j
    have cStored : StoresInt state (workSlot (gramIndex row.val k.val)) (values row k) := by
      simpa [rowPrefix] using stored row k
    have dStored : StoresInt state (workSlot (gramIndex k.val col)) (values k j) := by
      simpa [rowPrefix,kNeRow,j] using stored k j
    obtain ⟨cell,t0,c0,cellRun,cellCost,cellPC,cellStored,cellEffect⟩:=run_cell state k.val row.val col
      (values k k) (values row j) (values row k) (values k j) previous
      (by omega) (by omega) (by omega) (by simpa [inside] using pc) kreg rowreg colreg sp
      aStored bStored cStored dStored previousStored oneStored
      ((bounds k (by omega)).1) ((bounds j (by dsimp [j];omega)).2)
      ((bounds k (by omega)).2) ((bounds j (by dsimp [j];omega)).1) previousBound positive
    have cellDim : cell.getReg .x18=BitVec.ofNat 64 n :=
      (cellEffect.main .x18 (by simp [MainRegister])).trans dimension
    have cellCol : cell.getReg .x21=BitVec.ofNat 64 col :=
      (cellEffect.main .x21 (by simp [MainRegister])).trans colreg
    have tailFields:=tailEnd_fields .cell cell n col hn (by omega) cellPC cellDim cellCol
    let next:=tailEnd .cell cell
    have nextPC : next.pc=BitVec.ofNat 64 (4096+4*(if col+1<n then 116 else 159)) := tailFields.1
    have nextCol : next.getReg .x21=BitVec.ofNat 64 (col+1) := tailFields.2.1
    have toNext : LoopEffect state next [.x21] (rowWrites n row.val) := by
      apply (cellEffect.loop.trans tailFields.2.2).weaken
      · intro reg member;simpa [counter] using member
      · intro index member
        apply cellWrites_subset n row.val col inside index
        simpa using member
    have cellGrid : GramValuesStored cell
        (cellUpdate (rowPrefix values k row previous col) row j (rowFormula values k row j previous)) :=
      cell_effect_grid hn _ row j _ stored cellStored cellEffect
    have nextGrid : GramValuesStored next (rowPrefix values k row previous (col+1)) := by
      have update:=rowPrefix_next values k row j previous hkc
      rw [update] at cellGrid
      intro i j
      exact (cellGrid i j).frame (tailFields.2.2.memory _
        (by have bound:=gramIndex_bound i.val j.val (by omega) (by omega);omega) (by simp))
    obtain ⟨finish,t1,c1,restRun,restCost,result⟩:=ih next (col+1) (by omega) (by omega) nextPC
      ((toNext.main .x18 (by simp [MainRegister]) (by simp)).trans dimension)
      ((toNext.main .x19 (by simp [MainRegister]) (by simp)).trans kreg)
      ((toNext.main .x20 (by simp [MainRegister]) (by simp)).trans rowreg) nextCol
      ((toNext.main .x2 (by simp [MainRegister]) (by simp)).trans sp) nextGrid
      (toNext.frame _ dInside (rowWrites_previous hn k row) previousStored)
      (toNext.frame 282 (by decide) (rowWrites_one hn row) oneStored)
    refine ⟨finish,t0+2+t1,c0+2+c1,(cellRun.thenDo (run_tail .cell cell cellPC)).thenDo restRun,?_,
      ⟨result.pc,result.counter,result.stored,result.previousStored,result.oneStored,loop_join toNext result.effect⟩⟩
    rw [Nat.mul_succ]
    omega

theorem run_row {n : Nat} (hn : n≤8) (values : Fin n→Fin n→Int)
    (k row : Fin n) (hkr : k.val<row.val) (previous : Int)
    (bounds : RowBound values k row) (previousBound : previous.natAbs≤2^cellDivisorBits k.val) (positive : 0<previous)
    (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*116))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (kreg : state.getReg .x19=BitVec.ofNat 64 k.val)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 row.val)
    (colreg : state.getReg .x21=BitVec.ofNat 64 (k.val+1))
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (stored : GramValuesStored state values)
    (previousStored : StoresInt state (workSlot (determinantIndex k.val)) previous)
    (oneStored : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles≤(cellCycleBudget k.val+2)*(n-(k.val+1)) ∧
      RowResult state finish values k row previous := by
  apply run_rowLoop hn values k row hkr previous bounds previousBound positive (n-(k.val+1)) state (k.val+1)
    (by omega) (by omega) (by simpa [show k.val+1<n by omega] using pc)
    dimension kreg rowreg colreg sp
  · simpa only [rowPrefix_start] using stored
  · exact previousStored
  · exact oneStored

theorem run_clear (state : State) (k row col : Nat) (hk : k<8) (hr : row<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*159))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 row)
    (colreg : state.getReg .x21=BitVec.ofNat 64 col)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop) :
    ∃ finish,Runs Program.image state finish 9 9 ∧
      finish.pc=BitVec.ofNat 64 (4096+4*165) ∧
      StoresInt finish (workSlot (gramIndex row k)) 0 ∧
      WorkEffect state finish [gramIndex row k] := by
  have args:=setupEnd_arguments .clear state k row col kreg rowreg colreg
  have prep:=setupEnd_effect .clear state (by decide)
  have address : (setupEnd .clear state).getReg .x10=workSlot (gramIndex row k) :=
    args.1.trans (gramSlot_index row k)
  have bound:=gramIndex_bound row k hr hk
  have zero:=run_zero_int (setupEnd .clear state) (setupEnd_pc .clear state pc)
    (by rw [address];exact workSlot_safe _ (by omega))
  refine ⟨ProgramMemory.zeroEnd (setupEnd .clear state),(run_setup .clear state pc).thenDo zero.1,
    zero.2.pc.trans (setupEnd_return_mask .clear state pc),?_,?_⟩
  · simpa only [address] using zero.2.stored
  · exact prep.trans (zero.2.effect _ address (by omega) ((prep.main .x2 (by simp [MainRegister])).trans sp))

def completedRow {n : Nat} (values : Fin n→Fin n→Int) (k row : Fin n) (previous : Int) : Fin n→Fin n→Int :=
  cellUpdate (rowPrefix values k row previous n) row k 0

structure CompleteRowResult {n : Nat} (start finish : State) (values : Fin n→Fin n→Int)
    (k row : Fin n) (previous : Int) : Prop where
  pc : finish.pc=BitVec.ofNat 64 (4096+4*165)
  counter : finish.getReg .x21=BitVec.ofNat 64 n
  stored : GramValuesStored finish (completedRow values k row previous)
  previousStored : StoresInt finish (workSlot (determinantIndex k.val)) previous
  oneStored : StoresInt finish (workSlot 282) 1
  effect : LoopEffect start finish [.x21] (rowWrites n row.val)

theorem run_completeRow {n : Nat} (hn : n≤8) (values : Fin n→Fin n→Int)
    (k row : Fin n) (hkr : k.val<row.val) (previous : Int)
    (bounds : RowBound values k row) (previousBound : previous.natAbs≤2^cellDivisorBits k.val) (positive : 0<previous)
    (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*116))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (kreg : state.getReg .x19=BitVec.ofNat 64 k.val)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 row.val)
    (colreg : state.getReg .x21=BitVec.ofNat 64 (k.val+1))
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (stored : GramValuesStored state values)
    (previousStored : StoresInt state (workSlot (determinantIndex k.val)) previous)
    (oneStored : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles≤(cellCycleBudget k.val+2)*(n-(k.val+1))+9 ∧ CompleteRowResult state finish values k row previous := by
  obtain ⟨before,t,c,run,cost,result⟩:=run_row hn values k row hkr previous bounds previousBound positive state
    pc dimension kreg rowreg colreg sp stored previousStored oneStored
  obtain ⟨finish,clearRun,clearPC,clearStored,clearEffect⟩:=run_clear before k.val row.val n
    (by omega) (by omega) result.pc
    ((result.effect.main .x19 (by simp [MainRegister]) (by simp)).trans kreg)
    ((result.effect.main .x20 (by simp [MainRegister]) (by simp)).trans rowreg) result.counter
    ((result.effect.main .x2 (by simp [MainRegister]) (by simp)).trans sp)
  have clearAllowed : LoopEffect before finish [.x21] (rowWrites n row.val) := by
    apply clearEffect.loop.weaken
    · simp
    · intro index member
      have equal : index=gramIndex row.val k.val := by simpa using member
      subst index
      exact cellWrites_subset n row.val k.val k.isLt _ (by simp)
  have whole:=loop_join result.effect clearAllowed
  have clearBroad : WorkEffect before finish [256,257,258,259,280,281,gramIndex row.val k.val] := by
    refine ⟨clearEffect.main,?_⟩
    intro index inside outside
    apply clearEffect.memory index inside
    intro member
    have equal : index=gramIndex row.val k.val := by simpa using member
    subst index
    simp at outside
  have newGrid:=cell_effect_grid hn _ row k 0 result.stored clearStored clearBroad
  refine ⟨finish,t+9,c+9,run.thenDo clearRun,by omega,
    ⟨clearPC,(clearEffect.main .x21 (by simp [MainRegister])).trans result.counter,
      newGrid,?_,?_,whole⟩⟩
  · exact clearAllowed.frame _ (by unfold determinantIndex;omega) (rowWrites_previous hn k row) result.previousStored
  · exact clearAllowed.frame 282 (by decide) (rowWrites_one hn row) result.oneStored

def rowStartEnd (state : State) : State := RiscvZkvm.Rv64.execInstrBr state (.ADDI .x21 .x19 1)

theorem run_rowStart (state : State) (k : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*115))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k) :
    Runs Program.image state (rowStartEnd state) 1 1 ∧
    (rowStartEnd state).pc=BitVec.ofNat 64 (4096+4*116) ∧
    (rowStartEnd state).getReg .x21=BitVec.ofNat 64 (k+1) ∧
    LoopEffect state (rowStartEnd state) [.x21] [] := by
  refine ⟨Runs.ordinary (fetch_fast _ _ 115 (.base (.ADDI .x21 .x19 1)) (by decide) pc rfl) rfl,?_,?_,⟨?_,?_⟩⟩
  · simp [rowStartEnd,execInstrBr,MachineState.setPC,pc]
  · change state.getReg .x19+signExtend12 1#12=BitVec.ofNat 64 (k+1)
    rw [kreg]
    change BitVec.ofNat 64 k+BitVec.ofNat 64 1=_
    rw [←BitVec.ofNat_add]
  · intro reg saved outside
    have neq : reg≠.x21 := by simpa using outside
    cases reg <;> simp_all [rowStartEnd,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
  · intro index inside outside offset room;rfl

structure SweepRowResult {n : Nat} (start finish : State) (values : Fin n→Fin n→Int)
    (k row : Fin n) (previous : Int) : Prop where
  pc : finish.pc=BitVec.ofNat 64 (4096+4*(if row.val+1<n then 115 else 167))
  rowCounter : finish.getReg .x20=BitVec.ofNat 64 (row.val+1)
  colCounter : finish.getReg .x21=BitVec.ofNat 64 n
  stored : GramValuesStored finish (completedRow values k row previous)
  previousStored : StoresInt finish (workSlot (determinantIndex k.val)) previous
  oneStored : StoresInt finish (workSlot 282) 1
  effect : LoopEffect start finish [.x20,.x21] (rowWrites n row.val)

/-- One complete loop row, including column initialization and its row-loop
branch. This is the concrete unit used by the full Bareiss sweep induction. -/
theorem run_sweepRow {n : Nat} (hn : n≤8) (values : Fin n→Fin n→Int)
    (k row : Fin n) (hkr : k.val<row.val) (previous : Int)
    (bounds : RowBound values k row) (previousBound : previous.natAbs≤2^cellDivisorBits k.val) (positive : 0<previous)
    (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*115))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (kreg : state.getReg .x19=BitVec.ofNat 64 k.val)
    (rowreg : state.getReg .x20=BitVec.ofNat 64 row.val)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (stored : GramValuesStored state values)
    (previousStored : StoresInt state (workSlot (determinantIndex k.val)) previous)
    (oneStored : StoresInt state (workSlot 282) 1) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles≤(cellCycleBudget k.val+2)*(n-(k.val+1))+12 ∧ SweepRowResult state finish values k row previous := by
  have start:=run_rowStart state k.val pc kreg
  have effectStart:=start.2.2.2
  obtain ⟨before,t,c,run,cost,result⟩:=run_completeRow hn values k row hkr previous bounds previousBound positive
    (rowStartEnd state) start.2.1
    ((effectStart.main .x18 (by simp [MainRegister]) (by simp)).trans dimension)
    ((effectStart.main .x19 (by simp [MainRegister]) (by simp)).trans kreg)
    ((effectStart.main .x20 (by simp [MainRegister]) (by simp)).trans rowreg) start.2.2.1
    ((effectStart.main .x2 (by simp [MainRegister]) (by simp)).trans sp)
    (by intro i j;exact (stored i j).frame (effectStart.memory _
      (by have bound:=gramIndex_bound i.val j.val (by omega) (by omega);omega) (by simp)))
    (effectStart.frame _ (by unfold determinantIndex;omega) (by simp) previousStored)
    (effectStart.frame 282 (by decide) (by simp) oneStored)
  have toBefore : LoopEffect state before [.x21] (rowWrites n row.val) := by
    apply (effectStart.trans result.effect).weaken
    · intro reg member;simpa using member
    · intro index member;simpa using member
  have tailFields:=tailEnd_fields .row before n row.val hn (by omega) result.pc
    ((toBefore.main .x18 (by simp [MainRegister]) (by simp)).trans dimension)
    ((toBefore.main .x20 (by simp [MainRegister]) (by simp)).trans rowreg)
  have whole : LoopEffect state (tailEnd .row before) [.x20,.x21] (rowWrites n row.val) := by
    apply (toBefore.trans tailFields.2.2).weaken
    · intro reg member;simpa [counter,or_comm] using member
    · intro index member;simpa using member
  refine ⟨tailEnd .row before,1+t+2,1+c+2,(start.1.thenDo run).thenDo (run_tail .row before result.pc),
    by omega,⟨tailFields.1,tailFields.2.1,?_,?_,?_,?_,whole⟩⟩
  · exact (tailFields.2.2.main .x21 (by simp [MainRegister]) (by simp [counter])).trans result.counter
  · intro i j
    exact (result.stored i j).frame (tailFields.2.2.memory _
      (by have bound:=gramIndex_bound i.val j.val (by omega) (by omega);omega) (by simp))
  · exact tailFields.2.2.frame _ (by unfold determinantIndex;omega) (by simp) result.previousStored
  · exact tailFields.2.2.frame 282 (by decide) (by simp) result.oneStored

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
