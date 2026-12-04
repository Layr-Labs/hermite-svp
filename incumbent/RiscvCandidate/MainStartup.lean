import RiscvCandidate.MainExecution
import RiscvCandidate.ProgramSetWordStored
import RiscvCandidate.MainInputLoop

/-! Actual startup calls initialize the four integer constants used by LLL. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def constantEnd (state : State) (index : Fin 4) : State :=
  wordEnd (constantSetupEnd state index)

theorem run_constant (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) :
    ∃ steps,Runs Program.image state (constantEnd state index) steps steps ∧ steps≤21 := by
  have fields:=constantSetupEnd_fields state index pc
  have safe : SlotSafe ((constantSetupEnd state index).getReg .x10) := by
    rw [fields.2.2.1]
    apply indexedSlot_safe _ _ (by decide)
    have hi:=index.isLt;unfold Program.temporaryBase;omega
  obtain ⟨steps,run,bound⟩:=run_word (constantSetupEnd state index) fields.1 safe
  exact ⟨3+steps,(run_constantSetup state index pc).thenDo run,by omega⟩

theorem constantEnd_pc (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) :
    (constantEnd state index).pc=BitVec.ofNat 64 (4096+4*(13+3*index.val)) := by
  have fields:=constantSetupEnd_fields state index pc
  rw [constantEnd,(wordEnd_fields _ fields.1).1,fields.2.1]
  fin_cases index <;> rfl

theorem constantEnd_stores (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) :
    StoresInt (constantEnd state index) (temporarySlot (26+index.val)) (initialConstant index) := by
  have fields:=constantSetupEnd_fields state index pc
  refine ⟨wordNegative ((constantSetupEnd state index).getReg .x11),
    wordDigits (wordMagnitude ((constantSetupEnd state index).getReg .x11)),?_,?_⟩
  · have stored:=wordEnd_stores (constantSetupEnd state index) fields.1
    rwa [fields.2.2.1] at stored
  · rw [wordEnd_value,fields.2.2.2.1]
    fin_cases index <;> rfl

theorem constantEnd_registers (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) (reg : Reg)
    (h1 : reg≠.x1) (h5 : reg≠.x5) (h6 : reg≠.x6) (h7 : reg≠.x7)
    (h10 : reg≠.x10) (h11 : reg≠.x11) :
    (constantEnd state index).getReg reg=state.getReg reg := by
  have fields:=constantSetupEnd_fields state index pc
  exact ((wordEnd_fields _ fields.1).2.1 reg h5 h6 h7 h11).trans
    (fields.2.2.2.2.2 reg h1 h10 h11)

theorem constantEnd_memory (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) (address : BitVec 64)
    (h0 : address≠temporarySlot (26+index.val))
    (h8 : address≠temporarySlot (26+index.val)+8#64)
    (h16 : address≠temporarySlot (26+index.val)+16#64)
    (h24 : address≠temporarySlot (26+index.val)+24#64) :
    (constantEnd state index).getMem address=state.getMem address := by
  have fields:=constantSetupEnd_fields state index pc
  rw [constantEnd,(wordEnd_fields _ fields.1).2.2,fields.2.2.1]
  simp only [h0,h8,h16,h24,false_and,ite_false,and_false]
  exact fields.2.2.2.2.1 address

/-- A completed constant call preserves every disjoint integer slot. -/
theorem constantEnd_frame (state : State) (index : Fin 4) (address : BitVec 64)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val)))
    (safe : SlotSafe address) (apart : SlotsDisjoint address (temporarySlot (26+index.val))) :
    SlotMemoryEq state (constantEnd state index) address := by
  have targetSafe : SlotSafe (temporarySlot (26+index.val)) := by
    apply indexedSlot_safe _ _ (by decide)
    have hi:=index.isLt;unfold Program.temporaryBase;omega
  intro offset bound
  apply constantEnd_memory state index pc
  · simpa [wordAddress] using wordAddress_separate safe targetSafe apart offset 0 bound (show 0<4096 by decide)
  · exact wordAddress_separate safe targetSafe apart offset 8 bound (show 8<4096 by decide)
  · exact wordAddress_separate safe targetSafe apart offset 16 bound (show 16<4096 by decide)
  · exact wordAddress_separate safe targetSafe apart offset 24 bound (show 24<4096 by decide)

def constantsEnd (state : State) : State :=
  constantEnd (constantEnd (constantEnd (constantEnd state 0) 1) 2) 3

theorem run_constants (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*10)) :
    ∃ steps,Runs Program.image state (constantsEnd state) steps steps ∧ steps≤84 := by
  have p1:=constantEnd_pc state 0 pc
  have p2:=constantEnd_pc (constantEnd state 0) 1 p1
  have p3:=constantEnd_pc (constantEnd (constantEnd state 0) 1) 2 p2
  obtain ⟨n0,r0,b0⟩:=run_constant state 0 pc
  obtain ⟨n1,r1,b1⟩:=run_constant (constantEnd state 0) 1 p1
  obtain ⟨n2,r2,b2⟩:=run_constant (constantEnd (constantEnd state 0) 1) 2 p2
  obtain ⟨n3,r3,b3⟩:=run_constant (constantEnd (constantEnd (constantEnd state 0) 1) 2) 3 p3
  exact ⟨n0+n1+n2+n3,((r0.thenDo r1).thenDo r2).thenDo r3,by omega⟩

theorem constantsEnd_pc (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*10)) :
    (constantsEnd state).pc=BitVec.ofNat 64 (4096+4*22) := by
  exact constantEnd_pc _ 3 (constantEnd_pc _ 2 (constantEnd_pc _ 1 (constantEnd_pc _ 0 pc)))


theorem constantsEnd_registers (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*10)) (reg : Reg)
    (h1 : reg≠.x1) (h5 : reg≠.x5) (h6 : reg≠.x6) (h7 : reg≠.x7)
    (h10 : reg≠.x10) (h11 : reg≠.x11) :
    (constantsEnd state).getReg reg=state.getReg reg := by
  have p1:=constantEnd_pc state 0 pc
  have p2:=constantEnd_pc (constantEnd state 0) 1 p1
  have p3:=constantEnd_pc (constantEnd (constantEnd state 0) 1) 2 p2
  unfold constantsEnd
  rw [constantEnd_registers _ 3 p3 reg h1 h5 h6 h7 h10 h11,
      constantEnd_registers _ 2 p2 reg h1 h5 h6 h7 h10 h11,
      constantEnd_registers _ 1 p1 reg h1 h5 h6 h7 h10 h11,
      constantEnd_registers _ 0 pc reg h1 h5 h6 h7 h10 h11]

private theorem address_before_temporary (address : BitVec 64) (index : Fin 4) (offset : Nat)
    (low : address.toNat<Program.basisBase) (inside : offset<4096) :
    address≠wordAddress (temporarySlot (26+index.val)) offset := by
  have targetSafe : SlotSafe (temporarySlot (26+index.val)) := by
    apply indexedSlot_safe _ _ (by decide)
    have hi:=index.isLt;unfold Program.temporaryBase;omega
  have targetNat : (temporarySlot (26+index.val)).toNat=Program.temporaryBase+4096*(26+index.val) :=
    indexedSlot_toNat _ _ (by have hi:=index.isLt;unfold Program.temporaryBase;omega)
  intro equal
  have values:=congrArg BitVec.toNat equal
  rw [wordAddress_toNat targetSafe offset (by change offset≤4096;omega),targetNat] at values
  unfold Program.basisBase at low
  unfold Program.temporaryBase at values
  omega

theorem constantEnd_beforeBasisMemory (state : State) (index : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*index.val))) (address : BitVec 64)
    (low : address.toNat<Program.basisBase) :
    (constantEnd state index).getMem address=state.getMem address := by
  apply constantEnd_memory state index pc
  · simpa only [wordAddress,BitVec.add_zero] using address_before_temporary address index 0 low (by decide)
  · exact address_before_temporary address index 8 low (by decide)
  · exact address_before_temporary address index 16 low (by decide)
  · exact address_before_temporary address index 24 low (by decide)

theorem constantsEnd_beforeBasisMemory (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*10)) (address : BitVec 64)
    (low : address.toNat<Program.basisBase) :
    (constantsEnd state).getMem address=state.getMem address := by
  have p1:=constantEnd_pc state 0 pc
  have p2:=constantEnd_pc (constantEnd state 0) 1 p1
  have p3:=constantEnd_pc (constantEnd (constantEnd state 0) 1) 2 p2
  unfold constantsEnd
  rw [constantEnd_beforeBasisMemory _ 3 p3 address low,
      constantEnd_beforeBasisMemory _ 2 p2 address low,
      constantEnd_beforeBasisMemory _ 1 p1 address low,
      constantEnd_beforeBasisMemory _ 0 pc address low]

def inputZeroInstructions : List Instr := [.ADDI .x19 .x0 0,.ADDI .x20 .x0 0]
def inputZeroEnd (state : State) : State := inputZeroInstructions.foldl execInstrBr state

theorem run_inputZero (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*22)) :
    Runs Program.image state (inputZeroEnd state) 2 2 := by
  apply ProgramNormalize.run_path inputZeroInstructions [22,23] state rfl
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> simp [inputZeroInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i;fin_cases i <;> decide
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl

theorem inputZeroEnd_fields (state : State) :
    (inputZeroEnd state).pc=state.pc+8#64 ∧
    (inputZeroEnd state).getReg .x19=0#64 ∧ (inputZeroEnd state).getReg .x20=0#64 ∧
    (∀ address,(inputZeroEnd state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x19 → reg≠.x20 → (inputZeroEnd state).getReg reg=state.getReg reg) := by
  simp [inputZeroEnd,inputZeroInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,BitVec.add_assoc]
  intro reg h19 h20;cases reg <;> simp_all

def mainInputStart (state : State) : State :=
  inputZeroEnd (constantsEnd (stackEnd (entryEnd state false)))

theorem run_mainInputStart (state : State) (pc : state.pc=4096#64)
    (notOne : state.getReg .x12≠1#64) :
    ∃ steps,Runs Program.image state (mainInputStart state) steps steps ∧ steps≤91 := by
  have dimension : (state.getReg .x12=1#64) ↔ false=true := by simp [notOne]
  have firstPC:=(entryEnd_fields state false pc dimension).1
  have stackPC : (stackEnd (entryEnd state false)).pc=BitVec.ofNat 64 (4096+4*10) := by
    rw [(stackEnd_fields _).1,firstPC];rfl
  obtain ⟨steps,constantsRun,bound⟩:=run_constants (stackEnd (entryEnd state false)) stackPC
  have firstRun:=run_entry state false pc dimension
  have nextRun:=run_stack (entryEnd state false) firstPC
  have lastRun:=run_inputZero (constantsEnd (stackEnd (entryEnd state false))) (constantsEnd_pc _ stackPC)
  exact ⟨3+2+steps+2,((firstRun.thenDo nextRun).thenDo constantsRun).thenDo lastRun,by omega⟩

theorem mainInputStart_control (state : State) (n : Nat) (pc : state.pc=4096#64)
    (notOne : state.getReg .x12≠1#64) (hn : 0<n) (dimension : state.getReg .x12=BitVec.ofNat 64 n) :
    InputControl (mainInputStart state) n 0 := by
  unfold InputControl mainInputStart
  have one : (state.getReg .x12=1#64) ↔ false=true := by simp [notOne]
  have entryFields:=entryEnd_fields state false pc one
  have stackFields:=stackEnd_fields (entryEnd state false)
  have stackPC : (stackEnd (entryEnd state false)).pc=BitVec.ofNat 64 (4096+4*10) := by
    rw [stackFields.1,entryFields.1];rfl
  have zeroFields:=inputZeroEnd_fields (constantsEnd (stackEnd (entryEnd state false)))
  have size : 0<n*n := Nat.mul_pos hn hn
  refine ⟨?_,?_,?_⟩
  · rw [zeroFields.2.2.2.2 .x18 (by decide) (by decide),constantsEnd_registers _ stackPC .x18
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),stackFields.2.2.1,
      entryFields.2.2 .x12 (by decide),dimension]
  · rw [zeroFields.1,constantsEnd_pc _ stackPC]
    simp only [size,ite_true];rfl
  · intro _
    simpa only [Nat.zero_div,Nat.zero_mod] using And.intro zeroFields.2.1 zeroFields.2.2.1

theorem mainInputStart_inputMemory {n : Nat} (state : State) (basis : Basis n)
    (pc : state.pc=4096#64) (notOne : state.getReg .x12≠1#64) (hn : n≤8)
    (input : InputMemory basis state) : InputMemory basis (mainInputStart state) := by
  have one : (state.getReg .x12=1#64) ↔ false=true := by simp [notOne]
  have entryFields:=entryEnd_fields state false pc one
  have stackFields:=stackEnd_fields (entryEnd state false)
  have stackPC : (stackEnd (entryEnd state false)).pc=BitVec.ofNat 64 (4096+4*10) := by
    rw [stackFields.1,entryFields.1];rfl
  intro i j
  have bound : (inputWordAddress n j.val i.val).toNat<Program.basisBase := by
    have indexBound:=ProgramInitialInput.entry_index i j
    have square : n*n≤64 := by nlinarith
    have addressSmall : riscvInputBase+8*(1+n*i.val+j.val)<2^64 := by unfold riscvInputBase;omega
    change (riscvInputBase+8*(1+n*i.val+j.val))%2^64<Program.basisBase
    rw [Nat.mod_eq_of_lt addressSmall]
    unfold riscvInputBase Program.basisBase;omega
  rw [mainInputStart,(inputZeroEnd_fields _).2.2.2.1,
    constantsEnd_beforeBasisMemory _ stackPC _ bound,stackFields.2.2.2.1,entryFields.2.1]
  exact input i j


theorem temporaryConstant_safe (index : Fin 4) : SlotSafe (temporarySlot (26+index.val)) := by
  apply indexedSlot_safe _ _ (by decide)
  have hi:=index.isLt;unfold Program.temporaryBase;omega

theorem constantEnd_preservesConstant (state : State) (current preserved : Fin 4)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(10+3*current.val))) (different : preserved≠current)
    {value : Int} (stored : StoresInt state (temporarySlot (26+preserved.val)) value) :
    StoresInt (constantEnd state current) (temporarySlot (26+preserved.val)) value := by
  apply stored.frame
  apply constantEnd_frame state current _ pc (temporaryConstant_safe preserved)
  apply indexedSlot_disjoint
  · have hi:=preserved.isLt;unfold Program.temporaryBase;omega
  · have hi:=current.isLt;unfold Program.temporaryBase;omega
  · intro equal
    apply different
    apply Fin.ext
    omega

def ProgramConstants (state : State) : Prop :=
  ∀ index : Fin 4,StoresInt state (temporarySlot (26+index.val)) (initialConstant index)

theorem constantsEnd_stores_all (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*10)) :
    ProgramConstants (constantsEnd state) := by
  have p1:=constantEnd_pc state 0 pc
  have p2:=constantEnd_pc (constantEnd state 0) 1 p1
  have p3:=constantEnd_pc (constantEnd (constantEnd state 0) 1) 2 p2
  have s0:=constantEnd_stores state 0 pc
  have s1:=constantEnd_stores (constantEnd state 0) 1 p1
  have s2:=constantEnd_stores (constantEnd (constantEnd state 0) 1) 2 p2
  have s3:=constantEnd_stores (constantEnd (constantEnd (constantEnd state 0) 1) 2) 3 p3
  intro index
  fin_cases index
  · exact constantEnd_preservesConstant _ 3 0 p3 (by decide)
      (constantEnd_preservesConstant _ 2 0 p2 (by decide)
      (constantEnd_preservesConstant _ 1 0 p1 (by decide) s0))
  · exact constantEnd_preservesConstant _ 3 1 p3 (by decide)
      (constantEnd_preservesConstant _ 2 1 p2 (by decide) s1)
  · exact constantEnd_preservesConstant _ 3 2 p3 (by decide) s2
  · exact s3

theorem mainInputStart_constants (state : State) (pc : state.pc=4096#64)
    (notOne : state.getReg .x12≠1#64) : ProgramConstants (mainInputStart state) := by
  have one : (state.getReg .x12=1#64) ↔ false=true := by simp [notOne]
  have entryFields:=entryEnd_fields state false pc one
  have stackPC : (stackEnd (entryEnd state false)).pc=BitVec.ofNat 64 (4096+4*10) := by
    rw [(stackEnd_fields _).1,entryFields.1];rfl
  intro index
  apply (constantsEnd_stores_all _ stackPC index).frame
  intro offset bound
  exact (inputZeroEnd_fields _).2.2.2.1 _

theorem mainInputStart_stack (state : State) (pc : state.pc=4096#64)
    (notOne : state.getReg .x12≠1#64) : (mainInputStart state).getReg .x2=BitVec.ofNat 64 Program.stackTop := by
  have one : (state.getReg .x12=1#64) ↔ false=true := by simp [notOne]
  have entryFields:=entryEnd_fields state false pc one
  have stackPC : (stackEnd (entryEnd state false)).pc=BitVec.ofNat 64 (4096+4*10) := by
    rw [(stackEnd_fields _).1,entryFields.1];rfl
  rw [mainInputStart,(inputZeroEnd_fields _).2.2.2.2 .x2 (by decide) (by decide),
    constantsEnd_registers _ stackPC .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (stackEnd_fields _).2.1]

theorem temporaryConstant_basisDisjoint (index : Fin 4) (row col : Nat) (hr : row<8) (hc : col<8) :
    SlotsDisjoint (temporarySlot (26+index.val)) (basisSlot row col) := by
  have tempNat : (temporarySlot (26+index.val)).toNat=Program.temporaryBase+4096*(26+index.val) :=
    indexedSlot_toNat _ _ (by have hi:=index.isLt;unfold Program.temporaryBase;omega)
  have basisNat : (basisSlot row col).toNat=Program.basisBase+4096*(8*row+col) :=
    indexedSlot_toNat _ _ (by unfold Program.basisBase;omega)
  unfold SlotsDisjoint RegionsDisjoint
  rw [tempNat,basisNat]
  right
  unfold Program.basisBase Program.temporaryBase Program.integerBytes
  omega

/-- State at the first instruction of Gram setup for the general dimension path. -/
def mainBasisEnd {n : Nat} (basis : Basis n) : State :=
  inputLoopState (mainInputStart (riscvInitial Program.image basis)) n (n*n)

theorem run_mainBasisEnd {n : Nat} (basis : Basis n) (input : RiscvInput basis) (notOne : n≠1) :
    ∃ steps cycles,Runs Program.image (riscvInitial Program.image basis) (mainBasisEnd basis) steps cycles ∧
      cycles≤2587 ∧ (mainBasisEnd basis).pc=BitVec.ofNat 64 (4096+4*41) ∧
      (mainBasisEnd basis).getReg .x2=BitVec.ofNat 64 Program.stackTop ∧
      (mainBasisEnd basis).getReg .x18=BitVec.ofNat 64 n ∧
      ProgramConstants (mainBasisEnd basis) ∧ BasisStored (mainBasisEnd basis) (hexBasis basis) ∧
      ∀ i j : Fin n,InitialWordStored (mainBasisEnd basis) (basisSlot i.val j.val) (basis j i) := by
  have nle : n≤8 := input.2.1
  have registers:=ProgramInitialInput.initial_registers basis
  have notWord : (riscvInitial Program.image basis).getReg .x12≠1#64 := by
    rw [registers.2.2.2]
    intro equal
    have values:=congrArg BitVec.toNat equal
    change n%2^64=1 at values
    rw [Nat.mod_eq_of_lt (by omega)] at values
    exact notOne values
  have startControl:=mainInputStart_control (riscvInitial Program.image basis) n registers.1 notWord input.1 registers.2.2.2
  have startInput:=mainInputStart_inputMemory (riscvInitial Program.image basis) basis registers.1 notWord nle
    (initial_inputMemory basis nle)
  obtain ⟨setupSteps,setupRun,setupBound⟩:=run_mainInputStart (riscvInitial Program.image basis) registers.1 notWord
  obtain ⟨loopSteps,loopCycles,loopRun,loopBound,loopPC,basisStored,wordsStored⟩:=
    inputLoop_complete _ basis input.1 nle startControl startInput input.2.2.2
  have finalControl:=inputLoop_control (mainInputStart (riscvInitial Program.image basis)) n (n*n)
    input.1 nle (by omega) startControl
  refine ⟨_,_,setupRun.thenDo loopRun,by omega,loopPC,?_,finalControl.1,?_,basisStored,wordsStored⟩
  · rw [mainBasisEnd,inputLoop_registers _ n (n*n) input.1 nle (by omega) startControl .x2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mainInputStart_stack _ registers.1 notWord
  · intro index
    apply (mainInputStart_constants _ registers.1 notWord index).frame
    apply inputLoop_frame _ (n*n) _ input.1 nle (by omega) startControl (temporaryConstant_safe index)
    intro i j
    exact temporaryConstant_basisDisjoint index i.val j.val (by have h:=i.isLt;omega) (by have h:=j.isLt;omega)

end HermiteSVP.RiscvCandidate.MainExecution
