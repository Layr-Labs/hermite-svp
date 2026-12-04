import RiscvCandidate.MainInput

/-! Actual input-copy control flow, including the two bounded dimension loops. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg=
      if reg=.x0 then 0 else if reg=dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg,MachineState.getReg]
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg=state.getReg reg := rfl
private theorem reg_zero (state : State) : state.getReg .x0=0#64 := rfl
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc=word := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address=state.getMem address := rfl

def inputTailInstructions (moreCols moreRows : Bool) : List Instr :=
  [.ADDI .x20 .x20 1,.BLTU .x20 .x18 (-56)] ++
  (if moreCols then [] else [.ADDI .x19 .x19 1,.BLTU .x19 .x18 (-68)] ++
    if moreRows then [.ADDI .x20 .x0 0] else [])
def inputTailPositions (moreCols moreRows : Bool) : List Nat :=
  [37,38] ++ (if moreCols then [] else [39,40] ++ if moreRows then [23] else [])
def inputTailEnd (state : State) (moreCols moreRows : Bool) : State :=
  (inputTailInstructions moreCols moreRows).foldl execInstrBr state

private theorem ult_successor (value n : Nat) (hv : value<8) (hn : n≤8) :
    (BitVec.ofNat 64 value+1#64).ult (BitVec.ofNat 64 n)=decide (value+1<n) := by
  change (BitVec.ofNat 64 value+BitVec.ofNat 64 1).ult (BitVec.ofNat 64 n)=_
  rw [←BitVec.ofNat_add]
  simp only [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : value+1<2^64),
    Nat.mod_eq_of_lt (by omega : n<2^64)]

theorem run_inputTail (state : State) (n row col : Nat) (moreCols moreRows : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*37))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n)
    (cols : decide (col+1<n)=moreCols) (rows : decide (row+1<n)=moreRows) :
    Runs Program.image state (inputTailEnd state moreCols moreRows)
      (inputTailInstructions moreCols moreRows).length (inputTailInstructions moreCols moreRows).length := by
  have colTest : (BitVec.ofNat 64 col+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreCols := by
    exact (ult_successor col n (by omega) hn).trans cols
  have rowTest : (BitVec.ofNat 64 row+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreRows := by
    exact (ult_successor row n (by omega) hn).trans rows
  have dimRaw : state.regs .x18=BitVec.ofNat 64 n := dimension
  have rowRaw : state.regs .x19=BitVec.ofNat 64 row := rowReg
  have colRaw : state.regs .x20=BitVec.ofNat 64 col := colReg
  apply run_path (inputTailInstructions moreCols moreRows) (inputTailPositions moreCols moreRows) state
    (by cases moreCols <;> cases moreRows <;> rfl)
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> rfl
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;>
      simp [inputTailInstructions,inputTailPositions,execInstrBr,MachineState.getReg,
        MachineState.setReg,MachineState.setPC,pc,dimRaw,rowRaw,colRaw,colTest,rowTest] <;> rfl
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> simp [inputTailPositions]
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> rfl
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> rfl

theorem inputTailEnd_fields (state : State) (n row col : Nat) (moreCols moreRows : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*37))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n)
    (cols : decide (col+1<n)=moreCols) (rows : decide (row+1<n)=moreRows) :
    (inputTailEnd state moreCols moreRows).pc=
      BitVec.ofNat 64 (4096+4*(if moreCols || moreRows then 24 else 41)) ∧
    (inputTailEnd state moreCols moreRows).getReg .x19=
      BitVec.ofNat 64 (if moreCols then row else row+1) ∧
    (inputTailEnd state moreCols moreRows).getReg .x20=
      BitVec.ofNat 64 (if !moreCols && moreRows then 0 else col+1) ∧
    (∀ address,(inputTailEnd state moreCols moreRows).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x19 → reg≠.x20 →
      (inputTailEnd state moreCols moreRows).getReg reg=state.getReg reg) := by
  have colTest : (BitVec.ofNat 64 col+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreCols := by
    exact (ult_successor col n (by omega) hn).trans cols
  have rowTest : (BitVec.ofNat 64 row+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreRows := by
    exact (ult_successor row n (by omega) hn).trans rows
  have dimRaw : state.regs .x18=BitVec.ofNat 64 n := dimension
  have rowRaw : state.regs .x19=BitVec.ofNat 64 row := rowReg
  have colRaw : state.regs .x20=BitVec.ofNat 64 col := colReg
  cases moreCols <;> cases moreRows <;>
    simp [inputTailEnd,inputTailInstructions,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,MachineState.getMem,pc,
      dimRaw,rowRaw,colRaw,colTest,rowTest,BitVec.ofNat_add] <;>
    repeat' constructor
  all_goals first | rfl | (intro reg h19 h20;cases reg <;> simp_all)


/-- Natural-number bookkeeping for the exact row/column successor branches. -/
theorem inputIndex_next (n count : Nat) (hn : 0<n) (before : count<n*n) :
    (count+1)/n=(if count%n+1<n then count/n else count/n+1) ∧
    (count+1)%n=(if count%n+1<n then count%n+1 else 0) ∧
    ((count%n+1<n ∨ count/n+1<n) ↔ count+1<n*n) := by
  have remBound:=Nat.mod_lt count hn
  have quoBound : count/n<n := Nat.div_lt_of_lt_mul before
  have decomposition : count+1=(count%n+1)+n*(count/n) := by have h:=Nat.mod_add_div count n;omega
  constructor
  · rw [decomposition,Nat.add_mul_div_left _ _ hn]
    by_cases more : count%n+1<n
    · simp [more,Nat.div_eq_of_lt more]
    · have last : count%n+1=n := by omega
      simp only [more,last,ite_false]
      rw [Nat.div_self hn]
      simp [Nat.add_comm]
  constructor
  · rw [decomposition,Nat.add_mul_mod_self_left]
    by_cases more : count%n+1<n
    · simp [more,Nat.mod_eq_of_lt more]
    · have last : count%n+1=n := by omega
      simp [more,last]
  · have product : n*(count/n+1)≤n*n := Nat.mul_le_mul_left n (by omega)
    by_cases more : count%n+1<n
    · have after : count+1<n*n := by rw [decomposition];nlinarith
      simp [more,after]
    · have last : count%n+1=n := by omega
      rw [decomposition,last]
      have same : n+n*(count/n)=n*(count/n+1) := by ring
      rw [same,Nat.mul_lt_mul_left hn]
      simp [more]

def inputIterationEnd (state : State) (n row col : Nat) : State :=
  inputTailEnd (inputCellEnd state) (decide (col+1<n)) (decide (row+1<n))

/-- Each iteration executes one conversion and its real loop branches. -/
theorem run_inputIteration (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n) :
    ∃ steps cycles,Runs Program.image state (inputIterationEnd state n row col) steps cycles ∧
      steps≤36 ∧ cycles≤39 := by
  have firstPC:=inputCellEnd_pc state n row col pc dimension rowReg colReg
  have registers:=inputCellEnd_registers state n row col pc dimension rowReg colReg
  have nextDim : (inputCellEnd state).getReg .x18=BitVec.ofNat 64 n :=
    (registers .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans dimension
  have nextRow : (inputCellEnd state).getReg .x19=BitVec.ofNat 64 row :=
    (registers .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans rowReg
  have nextCol : (inputCellEnd state).getReg .x20=BitVec.ofNat 64 col :=
    (registers .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans colReg
  have tailRun:=run_inputTail (inputCellEnd state) n row col _ _ firstPC nextDim nextRow nextCol hn hr hc rfl rfl
  have tailBound : (inputTailInstructions (decide (col+1<n)) (decide (row+1<n))).length≤5 := by
    unfold inputTailInstructions
    split_ifs <;> simp
  obtain ⟨steps,cellRun,bound⟩:=run_inputCell state n row col pc dimension rowReg colReg hn hr hc
  exact ⟨_,_,cellRun.thenDo tailRun,by omega,by omega⟩

/-- The state after the first `count` cells, in row-major native order. -/
def inputLoopState (state : State) (n : Nat) : Nat → State
  | 0 => state
  | count+1 => inputIterationEnd (inputLoopState state n count) n (count/n) (count%n)

def InputControl (state : State) (n count : Nat) : Prop :=
  state.getReg .x18=BitVec.ofNat 64 n ∧
  state.pc=BitVec.ofNat 64 (4096+4*(if count<n*n then 24 else 41)) ∧
  (count<n*n → state.getReg .x19=BitVec.ofNat 64 (count/n) ∧ state.getReg .x20=BitVec.ofNat 64 (count%n))

theorem inputIteration_control (state : State) (n count : Nat)
    (hn : 0<n) (nle : n≤8) (before : count<n*n) (control : InputControl state n count) :
    InputControl (inputIterationEnd state n (count/n) (count%n)) n (count+1) := by
  have pc : state.pc=BitVec.ofNat 64 (4096+4*24) := by simpa only [before,ite_true] using control.2.1
  have hr : count/n<n := Nat.div_lt_of_lt_mul before
  have hc : count%n<n := Nat.mod_lt count hn
  have registers:=inputCellEnd_registers state n (count/n) (count%n) pc control.1
    (control.2.2 before).1 (control.2.2 before).2
  have nextDim : (inputCellEnd state).getReg .x18=BitVec.ofNat 64 n :=
    (registers .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans control.1
  have nextRow : (inputCellEnd state).getReg .x19=BitVec.ofNat 64 (count/n) :=
    (registers .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (control.2.2 before).1
  have nextCol : (inputCellEnd state).getReg .x20=BitVec.ofNat 64 (count%n) :=
    (registers .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (control.2.2 before).2
  have fields:=inputTailEnd_fields (inputCellEnd state) n (count/n) (count%n) _ _
    (inputCellEnd_pc state n (count/n) (count%n) pc control.1 (control.2.2 before).1 (control.2.2 before).2)
    nextDim nextRow nextCol nle hr hc rfl rfl
  have indices:=inputIndex_next n count hn before
  refine ⟨(fields.2.2.2.2 .x18 (by decide) (by decide)).trans nextDim,?_,?_⟩
  · rw [inputIterationEnd,fields.1]
    congr 2
    simp only [Bool.or_eq_true,decide_eq_true_eq,indices.2.2]
  · intro after
    constructor
    · rw [inputIterationEnd,fields.2.1,indices.1]
      simp only [decide_eq_true_eq]
    · rw [inputIterationEnd,fields.2.2.1,indices.2.1]
      by_cases more : count%n+1<n
      · simp [more]
      · have rows : count/n+1<n := (indices.2.2.mpr after).resolve_left more
        simp [more,rows]

theorem inputLoop_control (state : State) (n count : Nat)
    (hn : 0<n) (nle : n≤8) (within : count≤n*n) (initial : InputControl state n 0) :
    InputControl (inputLoopState state n count) n count := by
  induction count with
  | zero => exact initial
  | succ count ih =>
    exact inputIteration_control _ n count hn nle (by omega) (ih (by omega))

theorem run_inputLoop (state : State) (n count : Nat)
    (hn : 0<n) (nle : n≤8) (within : count≤n*n) (initial : InputControl state n 0) :
    ∃ steps cycles,Runs Program.image state (inputLoopState state n count) steps cycles ∧
      steps≤36*count ∧ cycles≤39*count := by
  induction count with
  | zero => exact ⟨0,0,Runs.zero _ _,by omega,by omega⟩
  | succ count ih =>
    obtain ⟨steps,cycles,run,stepsBound,cyclesBound⟩:=ih (by omega)
    have control:=inputLoop_control state n count hn nle (by omega) initial
    have before : count<n*n := by omega
    have pc : (inputLoopState state n count).pc=BitVec.ofNat 64 (4096+4*24) := by
      simpa only [before,ite_true] using control.2.1
    obtain ⟨nextSteps,nextCycles,nextRun,nextStepsBound,nextCyclesBound⟩:=run_inputIteration _ n
      (count/n) (count%n) pc control.1 (control.2.2 before).1 (control.2.2 before).2 nle
      (Nat.div_lt_of_lt_mul before) (Nat.mod_lt count hn)
    exact ⟨_,_,run.thenDo nextRun,by omega,by omega⟩


theorem inputTailEnd_memory (state : State) (moreCols moreRows : Bool) (address : BitVec 64) :
    (inputTailEnd state moreCols moreRows).getMem address=state.getMem address := by
  cases moreCols <;> cases moreRows <;>
    simp [inputTailEnd,inputTailInstructions,execInstrBr,MachineState.setReg,MachineState.getReg,
      MachineState.setPC,MachineState.getMem] <;> split_ifs <;> rfl

theorem inputIteration_memory (state : State) (n row col : Nat) (address : BitVec 64) :
    (inputIterationEnd state n row col).getMem address=(inputCellEnd state).getMem address :=
  inputTailEnd_memory _ _ _ address

theorem inputLoop_inputMemory {n : Nat} (state : State) (basis : Basis n) (count : Nat)
    (hn : 0<n) (nle : n≤8) (within : count≤n*n) (initial : InputControl state n 0)
    (input : InputMemory basis state) : InputMemory basis (inputLoopState state n count) := by
  induction count with
  | zero => exact input
  | succ count ih =>
    have before : count<n*n := by omega
    have control:=inputLoop_control state n count hn nle (by omega) initial
    have pc : (inputLoopState state n count).pc=BitVec.ofNat 64 (4096+4*24) := by
      simpa only [before,ite_true] using control.2.1
    have preserved:=inputCellEnd_inputMemory (inputLoopState state n count) basis
      ⟨count/n,Nat.div_lt_of_lt_mul before⟩ ⟨count%n,Nat.mod_lt count hn⟩ pc control.1
      (control.2.2 before).1 (control.2.2 before).2 nle (ih (by omega))
    intro i j
    rw [inputLoopState,inputIteration_memory]
    exact preserved i j

theorem inputLoop_frame {n : Nat} (state : State) (count : Nat) (address : BitVec 64)
    (hn : 0<n) (nle : n≤8) (within : count≤n*n) (initial : InputControl state n 0)
    (safe : SlotSafe address)
    (apart : ∀ i j : Fin n,SlotsDisjoint address (basisSlot i.val j.val)) :
    SlotMemoryEq state (inputLoopState state n count) address := by
  induction count with
  | zero => intro offset bound;rfl
  | succ count ih =>
    have before : count<n*n := by omega
    have control:=inputLoop_control state n count hn nle (by omega) initial
    have pc : (inputLoopState state n count).pc=BitVec.ofNat 64 (4096+4*24) := by
      simpa only [before,ite_true] using control.2.1
    have preserved:=inputCellEnd_frame (inputLoopState state n count) n (count/n) (count%n) address
      pc control.1 (control.2.2 before).1 (control.2.2 before).2 nle
      (Nat.div_lt_of_lt_mul before) (Nat.mod_lt count hn) safe
      (apart ⟨count/n,Nat.div_lt_of_lt_mul before⟩ ⟨count%n,Nat.mod_lt count hn⟩)
    intro offset bound
    rw [inputLoopState,inputIteration_memory,preserved offset bound]
    exact ih (by omega) offset bound

/-- Every visited basis cell has both its canonical integer and its initial
fixed-width low-limb representation, including zero. -/
theorem inputLoop_initialWords {n : Nat} (state : State) (basis : Basis n) (count : Nat)
    (hn : 0<n) (nle : n≤8) (within : count≤n*n) (initial : InputControl state n 0)
    (input : InputMemory basis state) (fits : EntriesFit riscvEntryBits basis) :
    ∀ i j : Fin n,n*i.val+j.val<count →
      InitialWordStored (inputLoopState state n count) (basisSlot i.val j.val) (basis j i) := by
  induction count with
  | zero => intro i j impossible;omega
  | succ count ih =>
    have before : count<n*n := by omega
    have control:=inputLoop_control state n count hn nle (by omega) initial
    have pc : (inputLoopState state n count).pc=BitVec.ofNat 64 (4096+4*24) := by
      simpa only [before,ite_true] using control.2.1
    have hr : count/n<n := Nat.div_lt_of_lt_mul before
    have hc : count%n<n := Nat.mod_lt count hn
    intro i j visited
    by_cases old : n*i.val+j.val<count
    · have earlier:=ih (by omega) i j old
      apply earlier.frame
      have apart : SlotsDisjoint (basisSlot i.val j.val) (basisSlot (count/n) (count%n)) := by
        apply matrixSlot_disjoint _ _ _ _ _ (by decide) (by have h:=i.isLt;omega)
          (by have h:=j.isLt;omega) (by omega) (by omega)
        by_contra! same
        have decomposition:=Nat.mod_add_div count n
        rw [same.1,same.2] at old
        omega
      have preserved:=inputCellEnd_frame (inputLoopState state n count) n (count/n) (count%n)
        (basisSlot i.val j.val) pc control.1 (control.2.2 before).1 (control.2.2 before).2
        nle hr hc (matrixSlot_safe _ _ _ (by decide) (by decide) (by have h:=i.isLt;omega)
          (by have h:=j.isLt;omega)) apart
      intro offset bound
      rw [inputLoopState,inputIteration_memory]
      exact preserved offset bound
    · have current : n*i.val+j.val=count := by omega
      have iEq : i.val=count/n := by
        rw [←current,Nat.mul_add_div hn,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
      have jEq : j.val=count%n := by
        rw [←current,Nat.add_mod]
        simp [Nat.mod_eq_of_lt j.isLt]
      have rowNow : (inputLoopState state n count).getReg .x19=BitVec.ofNat 64 i.val := by
        rw [iEq];exact (control.2.2 before).1
      have colNow : (inputLoopState state n count).getReg .x20=BitVec.ofNat 64 j.val := by
        rw [jEq];exact (control.2.2 before).2
      have stored:=inputCellEnd_initialWord (inputLoopState state n count) basis i j pc control.1
        rowNow colNow (inputLoop_inputMemory state basis count hn nle (by omega) initial input) fits
      apply stored.frame
      intro offset bound
      exact inputIteration_memory (inputLoopState state n count) n (count/n) (count%n) _

/-- All `n²` input cells have been converted when execution reaches Gram setup. -/
theorem inputLoop_complete {n : Nat} (state : State) (basis : Basis n)
    (hn : 0<n) (nle : n≤8) (initial : InputControl state n 0)
    (input : InputMemory basis state) (fits : EntriesFit riscvEntryBits basis) :
    ∃ steps cycles,Runs Program.image state (inputLoopState state n (n*n)) steps cycles ∧
      cycles≤2496 ∧ (inputLoopState state n (n*n)).pc=BitVec.ofNat 64 (4096+4*41) ∧
      BasisStored (inputLoopState state n (n*n)) (hexBasis basis) ∧
      ∀ i j : Fin n,InitialWordStored (inputLoopState state n (n*n)) (basisSlot i.val j.val) (basis j i) := by
  obtain ⟨steps,cycles,run,stepsBound,cyclesBound⟩:=run_inputLoop state n (n*n) hn nle (by omega) initial
  have control:=inputLoop_control state n (n*n) hn nle (by omega) initial
  have stored : ∀ i j : Fin n,InitialWordStored (inputLoopState state n (n*n))
      (basisSlot i.val j.val) (basis j i) := by
    intro i j
    exact inputLoop_initialWords state basis (n*n) hn nle (by omega) initial input fits i j
      (ProgramInitialInput.entry_index i j)
  refine ⟨steps,cycles,run,?_,?_,?_,stored⟩
  · have square : n*n≤64 := by nlinarith
    omega
  · simpa only [Nat.lt_irrefl,ite_false] using control.2.1
  · intro i j
    change StoresInt _ _ (((hexBasis basis).getRow i)[j.val])
    rw [hexBasis_entry]
    exact (stored i j).1


theorem inputTailEnd_registers (state : State) (moreCols moreRows : Bool) (reg : Reg)
    (h19 : reg≠.x19) (h20 : reg≠.x20) :
    (inputTailEnd state moreCols moreRows).getReg reg=state.getReg reg := by
  cases moreCols <;> cases moreRows <;>
    simp [inputTailEnd,inputTailInstructions,execInstrBr,MachineState.setReg,MachineState.getReg,
      MachineState.setPC] <;> split_ifs <;> cases reg <;> simp_all

theorem inputLoop_registers (state : State) (n count : Nat)
    (hn : 0<n) (nle : n≤8) (within : count≤n*n) (initial : InputControl state n 0) (reg : Reg)
    (h1 : reg≠.x1) (h5 : reg≠.x5) (h6 : reg≠.x6) (h7 : reg≠.x7)
    (h10 : reg≠.x10) (h11 : reg≠.x11) (h15 : reg≠.x15) (h19 : reg≠.x19) (h20 : reg≠.x20) :
    (inputLoopState state n count).getReg reg=state.getReg reg := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have before : count<n*n := by omega
    have control:=inputLoop_control state n count hn nle (by omega) initial
    have pc : (inputLoopState state n count).pc=BitVec.ofNat 64 (4096+4*24) := by
      simpa only [before,ite_true] using control.2.1
    rw [inputLoopState,inputIterationEnd,inputTailEnd_registers _ _ _ reg h19 h20,
      inputCellEnd_registers _ n (count/n) (count%n) pc control.1 (control.2.2 before).1
        (control.2.2 before).2 reg h1 h5 h6 h7 h10 h11 h15]
    exact ih (by omega)

end HermiteSVP.RiscvCandidate.MainExecution
