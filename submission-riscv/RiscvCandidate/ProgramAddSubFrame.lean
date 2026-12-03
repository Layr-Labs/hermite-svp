import RiscvCandidate.ProgramCompare
import RiscvCandidate.ProgramFast

/-! Concrete sign selection before the signed addition/subtraction digit loops.
The shared 144-byte save/restore frame is handled separately. -/
namespace HermiteSVP.RiscvCandidate.ProgramAddSubFrame
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramCompare
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def signWord (negative : Bool) : BitVec 64 := if negative then 1 else 0

theorem signWord_xor (left right : Bool) :
    signWord left ^^^ signWord right = signWord (left ^^ right) := by
  cases left <;> cases right <;> rfl

def leadInstructions : List Instr :=
  [.ADDI .x16 .x10 0,.ADDI .x17 .x11 0,.ADDI .x18 .x12 0,
   .LD .x19 .x17 0,.LD .x20 .x18 0,.XOR .x20 .x20 .x13]
def leadEnd (state : State) : State := leadInstructions.foldl execInstrBr state

private theorem ordinary_ld (state : State) (rd rs : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg rs + signExtend12 offset) 8=true) :
    ordinaryStep state (.base (.LD rd rs offset))=some (execInstrBr state (.LD rd rs offset)) := by
  change (if accessValid (state.getReg rs+signExtend12 offset) 8 then some _ else none)=_
  rw [access];rfl

theorem run_lead (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*608))
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12)) :
    Runs Program.image state (leadEnd state) 6 6 := by
  apply run_path leadInstructions [608,609,610,611,612,613] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [leadInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    · apply ordinary_ld _ .x19 .x17 0
      simpa [leadInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,signExtend12,wordAddress] using slotWord_access leftSafe 0 (by decide)
    · apply ordinary_ld _ .x20 .x18 0
      simpa [leadInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,signExtend12,wordAddress] using slotWord_access rightSafe 0 (by decide)
  · intro i; fin_cases i <;> rfl

theorem leadEnd_fields (state : State) :
    (leadEnd state).getReg .x16=state.getReg .x10 ∧
    (leadEnd state).getReg .x17=state.getReg .x11 ∧
    (leadEnd state).getReg .x18=state.getReg .x12 ∧
    (leadEnd state).getReg .x19=state.getMem (state.getReg .x11) ∧
    (leadEnd state).getReg .x20=state.getMem (state.getReg .x12) ^^^ state.getReg .x13 ∧
    (∀ address,(leadEnd state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg), reg≠.x16 → reg≠.x17 → reg≠.x18 → reg≠.x19 → reg≠.x20 →
      (leadEnd state).getReg reg=state.getReg reg) ∧
    (leadEnd state).pc=state.pc+24#64 := by
  simp [leadEnd,leadInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,BitVec.add_assoc]
  intro reg h16 h17 h18 h19 h20
  cases reg <;> simp_all

def signBranch (state : State) : State := execInstrBr state (.BEQ .x19 .x20 136)

theorem run_signBranch (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*614)) :
    Runs Program.image state (signBranch state) 1 1 := by
  exact Runs.ordinary (fetch_fast Program.image state 614 (.base (.BEQ .x19 .x20 136)) (by decide) pc (by rfl)) (by rfl)

theorem signBranch_pc (state : State) :
    (signBranch state).pc=state.pc+(if state.getReg .x19=state.getReg .x20 then 136#64 else 4#64) := by
  by_cases h : state.getReg .x19=state.getReg .x20 <;>
    simp [signBranch,execInstrBr,h,signExtend13,MachineState.setPC]

theorem signBranch_registers (state : State) (reg : Reg) :
    (signBranch state).getReg reg=state.getReg reg := beq_register _ _ _ _ _
theorem signBranch_memory (state : State) (address : BitVec 64) :
    (signBranch state).getMem address=state.getMem address := beq_memory _ _ _ _ _

def callCompare (state : State) : State := execInstrBr state (.JAL .x1 (-196))

theorem run_callCompare (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*615)) :
    Runs Program.image state (callCompare state) 1 1 := by
  exact Runs.ordinary (fetch_fast Program.image state 615 (.base (.JAL .x1 (-196))) (by decide) pc (by rfl)) (by rfl)

theorem callCompare_fields (state : State) :
    (callCompare state).pc=state.pc+signExtend21 (-196) ∧
    (callCompare state).getReg .x1=state.pc+4#64 ∧
    (∀ address,(callCompare state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x1 → (callCompare state).getReg reg=state.getReg reg) := by
  simp [callCompare,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
    MachineState.getMem]
  intro reg other; cases reg <;> simp_all

-- At this point compare_abs returned -1, 0, or +1 in x10.
def selectInstructions (order : Ordering) : List Instr :=
  [.BEQ .x10 .x0 280] ++ (if order=.eq then [] else [.BGE .x10 .x0 20]) ++
    (if order=.lt then [.ADDI .x5 .x17 0,.ADDI .x17 .x18 0,.ADDI .x18 .x5 0,.ADDI .x19 .x20 0] else [])
def selectPositions (order : Ordering) : List Nat :=
  [616] ++ (if order=.eq then [] else [617]) ++ (if order=.lt then [618,619,620,621] else [])
def selectEnd (state : State) (order : Ordering) : State := (selectInstructions order).foldl execInstrBr state

theorem run_select (state : State) (order : Ordering)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*616))
    (word : state.getReg .x10=orderWord order) :
    Runs Program.image state (selectEnd state order)
      (selectInstructions order).length (selectInstructions order).length := by
  have raw : state.regs .x10=orderWord order := word
  apply run_path (selectInstructions order) (selectPositions order) state (by cases order <;> rfl)
  · intro i; cases order <;> fin_cases i <;> rfl
  · intro i; cases order <;> fin_cases i <;>
      simp [selectInstructions,selectPositions,execInstrBr,MachineState.getReg,MachineState.setPC,
        raw,orderWord,signExtend13,pc]
  · intro i; cases order <;> fin_cases i <;> simp [selectPositions]
  · intro i; cases order <;> fin_cases i <;> rfl
  · intro i; cases order <;> fin_cases i <;> rfl

theorem selectEnd_fields (state : State) (order : Ordering)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*616))
    (word : state.getReg .x10=orderWord order) :
    (selectEnd state order).pc=BitVec.ofNat 64 (4096+4*(if order=.eq then 686 else 622)) ∧
    (selectEnd state order).getReg .x17=(if order=.lt then state.getReg .x18 else state.getReg .x17) ∧
    (selectEnd state order).getReg .x18=(if order=.lt then state.getReg .x17 else state.getReg .x18) ∧
    (selectEnd state order).getReg .x19=(if order=.lt then state.getReg .x20 else state.getReg .x19) ∧
    (∀ address,(selectEnd state order).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x5 → reg≠.x17 → reg≠.x18 → reg≠.x19 →
      (selectEnd state order).getReg reg=state.getReg reg) := by
  have raw : state.regs .x10=orderWord order := word
  cases order <;> simp [selectEnd,selectInstructions,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.getMem,raw,orderWord,signExtend12,signExtend13,pc]
  intro reg h5 h17 h18 h19
  cases reg <;> simp_all

inductive Mode | add | subtractLeft | subtractRight | zero
  deriving DecidableEq

def chooseMode (leftSign rightSign subtract : Bool) (first second : Nat) : Mode :=
  if leftSign=(rightSign ^^ subtract) then .add
  else if first<second then .subtractRight
  else if second<first then .subtractLeft else .zero

def modeIndex (mode : Mode) : Nat :=
  match mode with | .add => 648 | .subtractLeft | .subtractRight => 622 | .zero => 686

def Frame (start finish : State) : Prop :=
  ∀ (reg : Reg), reg≠.x1 → reg≠.x5 → reg≠.x6 → reg≠.x7 → reg≠.x8 → reg≠.x10 →
    reg≠.x16 → reg≠.x17 → reg≠.x18 → reg≠.x19 → reg≠.x20 →
    finish.getReg reg=start.getReg reg

def DispatchResult (start finish : State) (mode : Mode) (leftSign rightSign subtract : Bool) : Prop :=
  (∀ address,finish.getMem address=start.getMem address) ∧ Frame start finish ∧
  finish.getReg .x16=start.getReg .x10 ∧
  finish.getReg .x17=(if mode=.subtractRight then start.getReg .x12 else start.getReg .x11) ∧
  finish.getReg .x18=(if mode=.subtractRight then start.getReg .x11 else start.getReg .x12) ∧
  finish.getReg .x19=signWord (if mode=.subtractRight then rightSign ^^ subtract else leftSign) ∧
  finish.pc=BitVec.ofNat 64 (4096+4*modeIndex mode)

theorem stores_mem_eq (start finish : State) (address : BitVec 64) (negative : Bool) (digits : List Nat)
    (stored : Stores start address negative digits)
    (mem : ∀ location,finish.getMem location=start.getMem location) :
    Stores finish address negative digits := by
  simpa only [Stores,mem] using stored

/-- From the end of the common save frame, select addition, ordered subtraction,
or the exact-zero path. All comparisons execute the delivered image. -/
theorem run_dispatch (state : State) (leftSign rightSign subtract : Bool) (first second : List Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*608))
    (flip : state.getReg .x13=signWord subtract)
    (left : Stores state (state.getReg .x11) leftSign first)
    (right : Stores state (state.getReg .x12) rightSign second)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12)) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧
      steps≤10*max first.length second.length+22 ∧
      DispatchResult state finish (chooseMode leftSign rightSign subtract (limbValue first) (limbValue second))
        leftSign rightSign subtract := by
  let loaded:=leadEnd state
  let ready:=signBranch loaded
  have lf:=leadEnd_fields state
  have lp : loaded.pc=BitVec.ofNat 64 (4096+4*614) := by rw [lf.2.2.2.2.2.2.2,pc];rfl
  have entered : Runs Program.image state ready 7 7 := (run_lead state pc leftSafe rightSafe).thenDo (run_signBranch loaded lp)
  have lm (address : BitVec 64) : loaded.getMem address=state.getMem address := lf.2.2.2.2.2.1 address
  have lr (reg : Reg) (h16 : reg≠.x16) (h17 : reg≠.x17) (h18 : reg≠.x18) (h19 : reg≠.x19) (h20 : reg≠.x20) :
      loaded.getReg reg=state.getReg reg := lf.2.2.2.2.2.2.1 reg h16 h17 h18 h19 h20
  have rm (address : BitVec 64) : ready.getMem address=state.getMem address := (signBranch_memory loaded address).trans (lm address)
  have rr (reg : Reg) : ready.getReg reg=loaded.getReg reg := signBranch_registers loaded reg
  have ls : loaded.getReg .x19=signWord leftSign := lf.2.2.2.1.trans left.1
  have rs : loaded.getReg .x20=signWord (rightSign ^^ subtract) := by
    rw [lf.2.2.2.2.1,right.1,flip];exact signWord_xor rightSign subtract
  by_cases same : leftSign=(rightSign ^^ subtract)
  · refine ⟨ready,7,entered,by omega,?_,?_,?_,?_,?_,?_,?_⟩
    · exact rm
    · intro reg h1 h5 h6 h7 h8 h10 h16 h17 h18 h19 h20
      exact (rr reg).trans (lr reg h16 h17 h18 h19 h20)
    · exact (rr .x16).trans lf.1
    · simpa [chooseMode,same] using (rr .x17).trans lf.2.1
    · simpa [chooseMode,same] using (rr .x18).trans lf.2.2.1
    · simpa [chooseMode,same] using (rr .x19).trans ls
    · change ready.pc=_
      rw [signBranch_pc,lp,ls,rs]
      simp [chooseMode,same,modeIndex]
  · have different : loaded.getReg .x19≠loaded.getReg .x20 := by
      rw [ls,rs];cases leftSign <;> cases h : rightSign ^^ subtract <;> simp_all [signWord]
    have rp : ready.pc=BitVec.ofNat 64 (4096+4*615) := by rw [signBranch_pc,lp,if_neg different];rfl
    let called:=callCompare ready
    have cf:=callCompare_fields ready
    have cp : called.pc=BitVec.ofNat 64 (4096+4*566) := by rw [cf.1,rp];rfl
    have cm (address : BitVec 64) : called.getMem address=state.getMem address := (cf.2.2.1 address).trans (rm address)
    have cr (reg : Reg) (h1 : reg≠.x1) : called.getReg reg=loaded.getReg reg := (cf.2.2.2 reg h1).trans (rr reg)
    have cl : called.getReg .x11=state.getReg .x11 := (cr .x11 (by decide)).trans (lr .x11 (by decide) (by decide) (by decide) (by decide) (by decide))
    have crr : called.getReg .x12=state.getReg .x12 := (cr .x12 (by decide)).trans (lr .x12 (by decide) (by decide) (by decide) (by decide) (by decide))
    have lstore : Stores called (called.getReg .x11) leftSign first := by rw [cl];exact stores_mem_eq _ _ _ _ _ left cm
    have rstore : Stores called (called.getReg .x12) rightSign second := by rw [crr];exact stores_mem_eq _ _ _ _ _ right cm
    obtain ⟨compared,count,compareRun,budget,result⟩:=run_compare called leftSign rightSign first second cp lstore rstore
      (by rw [cl];exact leftSafe) (by rw [crr];exact rightSafe)
    have allRun : Runs Program.image state compared (8+count) (8+count) := entered.thenDo (run_callCompare ready rp) |>.thenDo compareRun
    have comparePc : compared.pc=BitVec.ofNat 64 (4096+4*616) := by rw [result.2.2.2,cf.2.1,rp];rfl
    have mm (address : BitVec 64) : compared.getMem address=state.getMem address := (result.2.1 address).trans (cm address)
    have mr (reg : Reg) (h1 : reg≠.x1) (h5 : reg≠.x5) (h6 : reg≠.x6) (h7 : reg≠.x7) (h8 : reg≠.x8) (h10 : reg≠.x10) :
        compared.getReg reg=loaded.getReg reg := (result.2.2.1 reg h5 h6 h7 h8 h10).trans (cr reg h1)
    have finish_case (order : Ordering) (mode : Mode)
        (word : compareWord (limbValue first) (limbValue second)=orderWord order)
        (choice : chooseMode leftSign rightSign subtract (limbValue first) (limbValue second)=mode)
        (modeRight : (mode=.subtractRight) ↔ order=.lt)
        (modePc : modeIndex mode=if order=.eq then 686 else 622) :
        ∃ finish steps,Runs Program.image state finish steps steps ∧
          steps≤10*max first.length second.length+22 ∧
          DispatchResult state finish (chooseMode leftSign rightSign subtract (limbValue first) (limbValue second))
            leftSign rightSign subtract := by
      let finish:=selectEnd compared order
      have word':compared.getReg .x10=orderWord order:=result.1.trans word
      have sf:=selectEnd_fields compared order comparePc word'
      rw [choice]
      refine ⟨finish,8+count+(selectInstructions order).length,
        allRun.thenDo (run_select compared order comparePc word'),?_,?_,?_,?_,?_,?_,?_,?_⟩
      · cases order <;> simp [selectInstructions] <;> omega
      · intro address;exact (sf.2.2.2.2.1 address).trans (mm address)
      · intro reg h1 h5 h6 h7 h8 h10 h16 h17 h18 h19 h20
        exact (sf.2.2.2.2.2 reg h5 h17 h18 h19).trans ((mr reg h1 h5 h6 h7 h8 h10).trans (lr reg h16 h17 h18 h19 h20))
      · exact (sf.2.2.2.2.2 .x16 (by decide) (by decide) (by decide) (by decide)).trans
          ((mr .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans lf.1)
      · simp only [modeRight]
        rw [sf.2.1,mr .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          mr .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),lf.2.1,lf.2.2.1]
      · simp only [modeRight]
        rw [sf.2.2.1,mr .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          mr .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),lf.2.1,lf.2.2.1]
      · simp only [modeRight]
        rw [sf.2.2.2.1,mr .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          mr .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),ls,rs]
        split_ifs <;> rfl
      · rw [sf.1,modePc]
    by_cases lt : limbValue first<limbValue second
    · exact finish_case .lt .subtractRight (by simp [compareWord,orderWord,lt])
        (by simp [chooseMode,same,lt]) (by simp) (by rfl)
    · by_cases gt : limbValue second<limbValue first
      · exact finish_case .gt .subtractLeft (by simp [compareWord,orderWord,lt,gt])
          (by simp [chooseMode,same,lt,gt]) (by simp) (by rfl)
      · exact finish_case .eq .zero (by simp [compareWord,orderWord,lt,gt])
          (by simp [chooseMode,same,lt,gt]) (by simp) (by rfl)

def lengthInstructions : List Instr := [.LD .x20 .x17 8,.LD .x21 .x18 8]
def lengthEnd (state : State) : State := lengthInstructions.foldl execInstrBr state

theorem run_lengths (state : State) (addition : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if addition then 648 else 622)))
    (leftSafe : SlotSafe (state.getReg .x17)) (rightSafe : SlotSafe (state.getReg .x18)) :
    Runs Program.image state (lengthEnd state) 2 2 := by
  apply run_path lengthInstructions (if addition then [648,649] else [622,623]) state (by cases addition <;> rfl)
  · intro i; cases addition <;> fin_cases i <;> rfl
  · intro i; cases addition <;> fin_cases i <;> simp [lengthInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i; cases addition <;> fin_cases i <;> simp
  · intro i; fin_cases i
    · exact ordinary_ld _ .x20 .x17 8 (slotWord_access leftSafe 1 (by decide))
    · apply ordinary_ld _ .x21 .x18 8
      simpa [lengthInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,signExtend12,wordAddress] using slotWord_access rightSafe 1 (by decide)
  · intro i; fin_cases i <;> rfl

theorem lengthEnd_fields (state : State) :
    (lengthEnd state).getReg .x20=state.getMem (state.getReg .x17+8#64) ∧
    (lengthEnd state).getReg .x21=state.getMem (state.getReg .x18+8#64) ∧
    (∀ address,(lengthEnd state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x20 → reg≠.x21 → (lengthEnd state).getReg reg=state.getReg reg) ∧
    (lengthEnd state).pc=state.pc+8#64 := by
  simp [lengthEnd,lengthInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,BitVec.add_assoc]
  intro reg h20 h21; cases reg <;> simp_all

def initInstructions (addition preferLeft : Bool) : List Instr :=
  (if addition then [.ADDI .x24 .x20 0,.BGEU .x20 .x21 8] ++
    (if preferLeft then [] else [.ADDI .x24 .x21 0]) else []) ++
  [.ADDI .x22 .x0 0,.ADDI .x23 .x0 0]
def initPositions (addition preferLeft : Bool) : List Nat :=
  if addition then [650,651] ++ (if preferLeft then [] else [652]) ++ [653,654] else [624,625]
def initEnd (state : State) (addition preferLeft : Bool) : State :=
  (initInstructions addition preferLeft).foldl execInstrBr state

theorem run_init (state : State) (addition preferLeft : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if addition then 650 else 624)))
    (order : (state.getReg .x20).ult (state.getReg .x21)=(!preferLeft)) :
    Runs Program.image state (initEnd state addition preferLeft)
      (initInstructions addition preferLeft).length (initInstructions addition preferLeft).length := by
  have raw : (state.regs .x20).ult (state.regs .x21)=(!preferLeft) := order
  apply run_path (initInstructions addition preferLeft) (initPositions addition preferLeft) state
    (by cases addition <;> cases preferLeft <;> rfl)
  · intro i; cases addition <;> cases preferLeft <;> fin_cases i <;> rfl
  · intro i; cases addition <;> cases preferLeft <;> fin_cases i <;>
      simp [initInstructions,initPositions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,raw,pc,signExtend12,signExtend13]
  · intro i; cases addition <;> cases preferLeft <;> fin_cases i <;> simp [initPositions]
  · intro i; cases addition <;> cases preferLeft <;> fin_cases i <;> rfl
  · intro i; cases addition <;> cases preferLeft <;> fin_cases i <;> rfl

theorem initEnd_fields (state : State) (addition preferLeft : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if addition then 650 else 624)))
    (order : (state.getReg .x20).ult (state.getReg .x21)=(!preferLeft)) :
    (initEnd state addition preferLeft).pc=BitVec.ofNat 64 (4096+4*(if addition then 655 else 626)) ∧
    (initEnd state addition preferLeft).getReg .x22=0#64 ∧
    (initEnd state addition preferLeft).getReg .x23=0#64 ∧
    (initEnd state addition preferLeft).getReg .x24=
      (if addition then if preferLeft then state.getReg .x20 else state.getReg .x21 else state.getReg .x24) ∧
    (∀ address,(initEnd state addition preferLeft).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x22 → reg≠.x23 → reg≠.x24 →
      (initEnd state addition preferLeft).getReg reg=state.getReg reg) := by
  have raw : (state.regs .x20).ult (state.regs .x21)=(!preferLeft) := order
  cases addition <;> cases preferLeft <;>
    simp [initEnd,initInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,raw,pc,signExtend12,signExtend13] <;>
    intro reg h22 h23 h24 <;> cases reg <;> simp_all

def digitStart (state : State) (addition : Bool) (leftLength rightLength : Nat) : State :=
  initEnd (lengthEnd state) addition (decide (rightLength≤leftLength))

/-- Read lengths and initialize both digit counters. Addition also computes the
maximum length; subtraction uses the already selected larger magnitude. -/
theorem run_digitStart (state : State) (addition : Bool) (leftLength rightLength : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if addition then 648 else 622)))
    (leftSafe : SlotSafe (state.getReg .x17)) (rightSafe : SlotSafe (state.getReg .x18))
    (leftLengthBound : leftLength≤256) (rightLengthBound : rightLength≤256)
    (left : state.getMem (state.getReg .x17+8#64)=BitVec.ofNat 64 leftLength)
    (right : state.getMem (state.getReg .x18+8#64)=BitVec.ofNat 64 rightLength) :
    ∃ steps,Runs Program.image state (digitStart state addition leftLength rightLength) steps steps ∧
      steps≤7 ∧
      (digitStart state addition leftLength rightLength).pc=BitVec.ofNat 64 (4096+4*(if addition then 655 else 626)) ∧
      (digitStart state addition leftLength rightLength).getReg .x20=BitVec.ofNat 64 leftLength ∧
      (digitStart state addition leftLength rightLength).getReg .x21=BitVec.ofNat 64 rightLength ∧
      (digitStart state addition leftLength rightLength).getReg .x22=0#64 ∧
      (digitStart state addition leftLength rightLength).getReg .x23=0#64 ∧
      (addition=true → (digitStart state addition leftLength rightLength).getReg .x24=BitVec.ofNat 64 (max leftLength rightLength)) ∧
      (∀ address,(digitStart state addition leftLength rightLength).getMem address=state.getMem address) ∧
      (∀ (reg : Reg),reg≠.x20 → reg≠.x21 → reg≠.x22 → reg≠.x23 → reg≠.x24 →
        (digitStart state addition leftLength rightLength).getReg reg=state.getReg reg) := by
  let loaded:=lengthEnd state
  let prefer:=decide (rightLength≤leftLength)
  have lf:=lengthEnd_fields state
  have lp : loaded.pc=BitVec.ofNat 64 (4096+4*(if addition then 650 else 624)) := by
    rw [lf.2.2.2.2,pc];cases addition <;> rfl
  have ll : loaded.getReg .x20=BitVec.ofNat 64 leftLength := lf.1.trans left
  have rl : loaded.getReg .x21=BitVec.ofNat 64 rightLength := lf.2.1.trans right
  have order : (loaded.getReg .x20).ult (loaded.getReg .x21)=(!prefer) := by
    rw [ll,rl]
    simp only [BitVec.ult,BitVec.toNat_ofNat,prefer]
    rw [Nat.mod_eq_of_lt (by omega : leftLength<2^64),Nat.mod_eq_of_lt (by omega : rightLength<2^64)]
    by_cases h : rightLength≤leftLength <;> simp_all
  have inf:=initEnd_fields loaded addition prefer lp order
  refine ⟨2+(initInstructions addition prefer).length,
    (run_lengths state addition pc leftSafe rightSafe).thenDo (run_init loaded addition prefer lp order),
    ?_,inf.1,?_,?_,inf.2.1,inf.2.2.1,?_,?_,?_⟩
  · cases addition <;> cases prefer <;> decide
  · exact (inf.2.2.2.2.2 .x20 (by decide) (by decide) (by decide)).trans ll
  · exact (inf.2.2.2.2.2 .x21 (by decide) (by decide) (by decide)).trans rl
  · intro h; subst addition
    change (initEnd loaded true prefer).getReg .x24=_
    rw [inf.2.2.2.1,ll,rl]
    by_cases h : rightLength≤leftLength
    · simp [prefer,h,Nat.max_eq_left h]
    · simp [prefer,h,Nat.max_eq_right (by omega : leftLength≤rightLength)]
  · intro address;exact (inf.2.2.2.2.1 address).trans (lf.2.2.1 address)
  · intro reg h20 h21 h22 h23 h24
    exact (inf.2.2.2.2.2 reg h22 h23 h24).trans (lf.2.2.2.1 reg h20 h21)

end HermiteSVP.RiscvCandidate.ProgramAddSubFrame
