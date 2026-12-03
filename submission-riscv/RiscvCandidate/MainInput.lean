import RiscvCandidate.MainExecution
import RiscvCandidate.ProgramSetWordStored
import RiscvCandidate.ProgramInitialInput
import RiscvCandidate.FoldProjection
import RiscvCandidate.ProgramFast

/-! Concrete input conversion: the row-major challenge matrix becomes native basis rows. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg=
      if reg=.x0 then 0 else if reg=dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg,MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc=word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg=state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address=state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0=0#64 := rfl

def inputWordAddress (n row col : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (riscvInputBase+8*(1+n*col+row))

theorem inputWordAddress_safe (n row col : Nat) (hn : n≤8) (hr : row<n) (hc : col<n) :
    accessValid (inputWordAddress n row col) 8=true := by
  have prod : n*col≤64 := by nlinarith
  have small : riscvInputBase+8*(1+n*col+row)<2^64 := by unfold riscvInputBase;omega
  have address : (inputWordAddress n row col).toNat=riscvInputBase+8*(1+n*col+row) := by
    exact Nat.mod_eq_of_lt small
  simp only [accessValid,rangeValid,address,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · unfold riscvInputBase MEMORY_BYTES;omega
  · simp [riscvInputBase,Nat.add_mod]

theorem inputWordAddress_calc (n row col : Nat) :
    (((BitVec.ofNat 64 col * BitVec.ofNat 64 n)+BitVec.ofNat 64 row) <<< 3)+65544#64=
      inputWordAddress n row col := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change ((BitVec.ofNat 64 col * BitVec.ofNat 64 n)+BitVec.ofNat 64 row)*8#64+65544#64=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add]
  change BitVec.ofNat 64 (col*n+row)*BitVec.ofNat 64 8+BitVec.ofNat 64 65544=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add]
  congr 1
  unfold riscvInputBase
  ring

theorem inputDestination_calc (row col : Nat) :
    (((BitVec.ofNat 64 row <<< 3)+BitVec.ofNat 64 col) <<< 12)+1048576#64=basisSlot row col := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 64 row*BitVec.ofNat 64 8+BitVec.ofNat 64 col)*
    BitVec.ofNat 64 4096+BitVec.ofNat 64 1048576=_
  rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  unfold basisSlot matrixSlot indexedSlot Program.basisBase
  congr 1
  ring

def inputMulEnd (state : State) : State := execInstrBr state (.MUL .x5 .x20 .x18)
def inputSetupInstructions : List Instr :=
  [.ADD .x5 .x5 .x19,.SLLI .x5 .x5 3,.LUI .x6 16,.ADDI .x6 .x6 8,
   .ADD .x5 .x5 .x6,.LD .x11 .x5 0,.SLLI .x10 .x19 3,.ADD .x10 .x10 .x20,
   .SLLI .x10 .x10 12,.LUI .x15 256,.ADD .x10 .x10 .x15,.JAL .x1 1992]
def inputSetupEnd (state : State) : State := inputSetupInstructions.foldl execInstrBr (inputMulEnd state)

theorem inputSetupEnd_fields (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col) :
    (inputSetupEnd state).pc=BitVec.ofNat 64 (4096+4*534) ∧
    (inputSetupEnd state).getReg .x1=BitVec.ofNat 64 (4096+4*37) ∧
    (inputSetupEnd state).getReg .x10=basisSlot row col ∧
    (inputSetupEnd state).getReg .x11=state.getMem (inputWordAddress n row col) ∧
    (∀ address,(inputSetupEnd state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x1 → reg≠.x5 → reg≠.x6 → reg≠.x10 → reg≠.x11 → reg≠.x15 →
      (inputSetupEnd state).getReg reg=state.getReg reg) := by
  simp only [inputSetupEnd,inputSetupInstructions,inputMulEnd,List.foldl_cons,List.foldl_nil,
    execInstrBr,pc_set,reg_pc,reg_set,mem_pc,MachineState.getMem_setReg,reg_zero,
    signExtend12,signExtend21]
  simp only [reduceCtorEq,↓reduceIte,dimension,rowReg,colReg,pc]
  constructor
  · decide
  constructor
  · decide
  constructor
  · exact inputDestination_calc row col
  constructor
  · change state.getMem (((BitVec.ofNat 64 col*BitVec.ofNat 64 n+BitVec.ofNat 64 row) <<< 3)+65544#64+0#64)=_
    rw [BitVec.add_zero,inputWordAddress_calc]
  constructor
  · intro address;trivial
  · intro reg h1 h5 h6 h10 h11 h15
    cases reg <;> simp_all [reg_zero]

theorem run_inputSetup (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (safe : accessValid (inputWordAddress n row col) 8=true) :
    Runs Program.image state (inputSetupEnd state) 13 16 := by
  have first : Runs Program.image state (inputMulEnd state) 1 4 := by
    exact Runs.ordinary (fetch_fast _ _ 24 (.base (.MUL .x5 .x20 .x18)) (by decide) pc rfl) rfl
  have rest : Runs Program.image (inputMulEnd state) (inputSetupEnd state) 12 12 := by
    apply run_path inputSetupInstructions [25,26,27,28,29,30,31,32,33,34,35,36] (inputMulEnd state) rfl
    · intro i;fin_cases i <;> rfl
    · intro i;fin_cases i <;>
        simp [inputSetupInstructions,inputMulEnd,execInstrBr,MachineState.setPC,pc]
    · intro i;fin_cases i <;> decide
    · intro i;fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · simp only [inputSetupInstructions,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,
        ordinaryStep,memoryArgumentsValid,memAccess]
        simp only [inputMulEnd,execInstrBr,reg_pc,reg_set,reg_zero,signExtend12,
        reduceCtorEq,↓reduceIte,dimension,rowReg,colReg]
        change (if accessValid (((BitVec.ofNat 64 col*BitVec.ofNat 64 n+BitVec.ofNat 64 row) <<< 3)+65544#64+0#64) 8 then _ else none)=_
        rw [BitVec.add_zero,inputWordAddress_calc,safe]
        rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · intro i;fin_cases i <;> rfl
  exact first.thenDo rest

def inputCellEnd (state : State) : State := wordEnd (inputSetupEnd state)

theorem run_inputCell (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n) :
    ∃ steps,Runs Program.image state (inputCellEnd state) steps (steps+3) ∧ steps≤31 := by
  have fields:=inputSetupEnd_fields state n row col pc dimension rowReg colReg
  have slot : SlotSafe ((inputSetupEnd state).getReg .x10) := by
    rw [fields.2.2.1]
    exact matrixSlot_safe _ _ _ (by decide) (by decide) (by omega) (by omega)
  obtain ⟨steps,run,bound⟩:=run_word (inputSetupEnd state) fields.1 slot
  refine ⟨13+steps,?_,by omega⟩
  have firstRun:=run_inputSetup state n row col pc dimension rowReg colReg (inputWordAddress_safe n row col hn hr hc)
  simpa only [inputCellEnd,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.reduceAdd] using firstRun.thenDo run

theorem inputCellEnd_pc (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col) :
    (inputCellEnd state).pc=BitVec.ofNat 64 (4096+4*37) := by
  have fields:=inputSetupEnd_fields state n row col pc dimension rowReg colReg
  rw [inputCellEnd,(wordEnd_fields _ fields.1).1,fields.2.1]
  rfl

theorem inputCellEnd_stores (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col) :
    StoresInt (inputCellEnd state) (basisSlot row col)
      (state.getMem (inputWordAddress n row col)).toInt := by
  have fields:=inputSetupEnd_fields state n row col pc dimension rowReg colReg
  refine ⟨wordNegative ((inputSetupEnd state).getReg .x11),
    wordDigits (wordMagnitude ((inputSetupEnd state).getReg .x11)),?_,?_⟩
  · have stored:=wordEnd_stores (inputSetupEnd state) fields.1
    rwa [fields.2.2.1] at stored
  · rw [wordEnd_value,fields.2.2.2.1]

theorem inputCellEnd_registers (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col) (reg : Reg)
    (h1 : reg≠.x1) (h5 : reg≠.x5) (h6 : reg≠.x6) (h7 : reg≠.x7)
    (h10 : reg≠.x10) (h11 : reg≠.x11) (h15 : reg≠.x15) :
    (inputCellEnd state).getReg reg=state.getReg reg := by
  have fields:=inputSetupEnd_fields state n row col pc dimension rowReg colReg
  exact ((wordEnd_fields _ fields.1).2.1 reg h5 h6 h7 h11).trans
    (fields.2.2.2.2.2 reg h1 h5 h6 h10 h11 h15)

theorem inputCellEnd_memory (state : State) (n row col : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col) (address : BitVec 64)
    (h0 : address≠basisSlot row col) (h8 : address≠basisSlot row col+8#64)
    (h16 : address≠basisSlot row col+16#64) (h24 : address≠basisSlot row col+24#64) :
    (inputCellEnd state).getMem address=state.getMem address := by
  have fields:=inputSetupEnd_fields state n row col pc dimension rowReg colReg
  rw [inputCellEnd,(wordEnd_fields _ fields.1).2.2,fields.2.2.1]
  simp only [h0,h8,h16,h24,ite_false,and_false]
  exact fields.2.2.2.2.1 address

/-- Original serialized input cells remain available throughout conversion. -/
def InputMemory {n : Nat} (basis : Basis n) (state : State) : Prop :=
  ∀ i j : Fin n,state.getMem (inputWordAddress n j.val i.val)=BitVec.ofInt 64 (basis i j)

theorem initial_inputMemory {n : Nat} (basis : Basis n) (hn : n≤8) :
    InputMemory basis (riscvInitial Program.image basis) := by
  intro i j
  exact ProgramInitialInput.input_entry basis hn i j

theorem inputCellEnd_basis {n : Nat} (state : State) (basis : Basis n) (row col : Fin n)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row.val)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col.val)
    (input : InputMemory basis state) (fits : EntriesFit riscvEntryBits basis) :
    StoresInt (inputCellEnd state) (basisSlot row.val col.val) (basis col row) := by
  have stored:=inputCellEnd_stores state n row.val col.val pc dimension rowReg colReg
  rw [input col row] at stored
  have decode : (BitVec.ofInt 64 (basis col row)).toInt=basis col row := by
    have bound:=fits col row
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> norm_num [riscvEntryBits] at * <;> omega
  rwa [decode] at stored


theorem inputCellEnd_frame (state : State) (n row col : Nat) (address : BitVec 64)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n)
    (safe : SlotSafe address) (apart : SlotsDisjoint address (basisSlot row col)) :
    SlotMemoryEq state (inputCellEnd state) address := by
  have targetSafe : SlotSafe (basisSlot row col) :=
    matrixSlot_safe _ _ _ (by decide) (by decide) (by omega) (by omega)
  intro offset bound
  apply inputCellEnd_memory state n row col pc dimension rowReg colReg
  · simpa [wordAddress] using wordAddress_separate safe targetSafe apart offset 0 bound (show 0<4096 by decide)
  · exact wordAddress_separate safe targetSafe apart offset 8 bound (show 8<4096 by decide)
  · exact wordAddress_separate safe targetSafe apart offset 16 bound (show 16<4096 by decide)
  · exact wordAddress_separate safe targetSafe apart offset 24 bound (show 24<4096 by decide)

theorem inputWordAddress_separate (n i j row col offset : Nat)
    (hn : n≤8) (hi : i<n) (hj : j<n) (hr : row<8) (hc : col<8) (ho : offset<4096) :
    inputWordAddress n i j≠wordAddress (basisSlot row col) offset := by
  have prod : n*j≤64 := by nlinarith
  have small : riscvInputBase+8*(1+n*j+i)<2^64 := by unfold riscvInputBase;omega
  have sourceNat : (inputWordAddress n i j).toNat=riscvInputBase+8*(1+n*j+i) := Nat.mod_eq_of_lt small
  have targetSafe : SlotSafe (basisSlot row col) :=
    matrixSlot_safe _ _ _ (by decide) (by decide) hr hc
  have targetNat : (basisSlot row col).toNat=Program.basisBase+4096*(8*row+col) :=
    indexedSlot_toNat _ _ (by unfold Program.basisBase;omega)
  intro equal
  have values:=congrArg BitVec.toNat equal
  rw [sourceNat,wordAddress_toNat targetSafe offset (by change offset≤4096;omega),targetNat] at values
  unfold riscvInputBase Program.basisBase at values
  omega

theorem inputCellEnd_inputMemory {n : Nat} (state : State) (basis : Basis n) (row col : Fin n)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row.val)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col.val)
    (hn : n≤8) (input : InputMemory basis state) : InputMemory basis (inputCellEnd state) := by
  intro i j
  rw [inputCellEnd_memory state n row.val col.val pc dimension rowReg colReg]
  · exact input i j
  · simpa only [wordAddress,BitVec.add_zero] using
      inputWordAddress_separate n j.val i.val row.val col.val 0 hn j.isLt i.isLt
      (by have h:=row.isLt;omega) (by have h:=col.isLt;omega) (by decide)
  all_goals
    apply inputWordAddress_separate n j.val i.val row.val col.val _ hn j.isLt i.isLt
      (by have h:=row.isLt;omega) (by have h:=col.isLt;omega)
    decide

/-- Initial Gram dot products read a fixed low limb, even for canonical zero. -/
def InitialWordStored (state : State) (address : BitVec 64) (value : Int) : Prop :=
  StoresInt state address value ∧
  state.getMem address=(if value<0 then 1#64 else 0#64) ∧
  state.getMem (address+16#64)=BitVec.ofNat 64 value.natAbs

theorem InitialWordStored.frame {start finish : State} {address : BitVec 64} {value : Int}
    (stored : InitialWordStored start address value) (frame : SlotMemoryEq start finish address) :
    InitialWordStored finish address value := by
  refine ⟨stored.1.frame frame,?_,?_⟩
  · have atZero:=frame 0 (by decide)
    simp only [wordAddress,BitVec.add_zero] at atZero
    exact atZero.trans stored.2.1
  · exact (frame 16 (by decide)).trans stored.2.2

theorem inputCellEnd_initialWord {n : Nat} (state : State) (basis : Basis n) (row col : Fin n)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*24))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row.val)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col.val)
    (input : InputMemory basis state) (fits : EntriesFit riscvEntryBits basis) :
    InitialWordStored (inputCellEnd state) (basisSlot row.val col.val) (basis col row) := by
  have fields:=inputSetupEnd_fields state n row.val col.val pc dimension rowReg colReg
  have wordValue : ((inputSetupEnd state).getReg .x11).toInt=basis col row := by
    rw [fields.2.2.2.1,input col row]
    have bound:=fits col row
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> norm_num [riscvEntryBits] at * <;> omega
  have magnitudeValue : (wordMagnitude ((inputSetupEnd state).getReg .x11)).toNat=(basis col row).natAbs := by
    have value:=congrArg Int.natAbs (wordEnd_value (inputSetupEnd state))
    rw [signedLimbValue_natAbs,wordDigits_value,wordValue] at value
    exact value
  refine ⟨inputCellEnd_basis state basis row col pc dimension rowReg colReg input fits,?_,?_⟩
  · have stored:=wordEnd_stores (inputSetupEnd state) fields.1
    rw [fields.2.2.1] at stored
    apply stored.1.trans
    simp only [wordNegative,BitVec.slt_eq_decide,wordValue,BitVec.toInt_zero,decide_eq_true_eq]
    split_ifs <;> rfl
  · have low:=(wordEnd_limbCells (inputSetupEnd state) fields.1).1
    rw [fields.2.2.1] at low
    apply low.trans
    apply BitVec.eq_of_toNat_eq
    rw [lowLimb32_toNat,magnitudeValue,BitVec.toNat_ofNat]
    have bound:=fits col row
    change (basis col row).natAbs<2^16 at bound
    rw [Nat.mod_eq_of_lt (by unfold limbBase;omega),Nat.mod_eq_of_lt (by omega)]

end HermiteSVP.RiscvCandidate.MainExecution
