import RiscvCandidate.ProgramNormalize
import RiscvCandidate.ProgramFast

/-! Concrete unsigned-magnitude comparison for canonical signed integer slots. -/
namespace HermiteSVP.RiscvCandidate.ProgramCompare
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def compareWord (first second : Nat) : BitVec 64 :=
  if first<second then -1#64 else if second<first then 1#64 else 0#64

theorem value_snoc_lt {first second : List Nat} {a b : Nat}
    (same : first.length=second.length) (valid : ValidLimbs first)
    (less : a<b) : limbValue (first++[a])<limbValue (second++[b]) := by
  have small:=limbValue_lt_pow first valid
  have product:=Nat.mul_le_mul_left (limbBase^first.length) (show a+1≤b by omega)
  have positive:0<limbBase^first.length:=Nat.pow_pos (by decide)
  simp only [limbValue_append,limbValue,Nat.mul_zero,Nat.add_zero,←same]
  nlinarith

theorem compare_snoc (first second : List Nat) (a b : Nat)
    (same : first.length=second.length) (leftValid:ValidLimbs first) (rightValid:ValidLimbs second) :
    compareWord (limbValue (first++[a])) (limbValue (second++[b])) =
      if a<b then -1#64 else if b<a then 1#64 else compareWord (limbValue first) (limbValue second) := by
  by_cases hab:a<b
  · have h:=value_snoc_lt same leftValid hab
    simp [compareWord,hab,h]
  · by_cases hba:b<a
    · have h:=value_snoc_lt same.symm rightValid hba
      simp [compareWord,hab,hba,h,show ¬limbValue (first++[a])<limbValue (second++[b]) from by omega]
    · have eq:a=b:=by omega
      subst b
      simp [compareWord,hab,hba,limbValue_append,limbValue,←same]

theorem value_lt_of_length_lt (first second : List Nat) (valid:ValidLimbs first)
    (canonical:second≠[]→second.getLast!≠0) (shorter:first.length<second.length) :
    limbValue first<limbValue second := by
  induction second using List.reverseRecOn with
  | nil=>simp at shorter
  | append_singleton second last _=>
    have lastPositive:0<last:=by have h:=canonical (by simp); simp at h; omega
    have length:first.length≤second.length:=by simpa using shorter
    have upper:=limbValue_lt_pow first valid
    have powers:=Nat.pow_le_pow_right (show 0<limbBase by decide) length
    have product:=Nat.le_mul_of_pos_right (limbBase^second.length) lastPositive
    simp only [limbValue_append,limbValue,Nat.mul_zero,Nat.add_zero]
    omega

def returnIndex (order:Ordering):Nat:=match order with |.lt=>580|.gt=>582|.eq=>584
def orderWord (order:Ordering):BitVec 64:=match order with |.lt=> -1#64|.gt=>1#64|.eq=>0#64
def returnInstructions (order:Ordering):List Instr:=
  [.ADDI .x10 .x0 (match order with|.lt=> -1|.gt=>1|.eq=>0),.JALR .x0 .x1 0]
def returnEnd (state:State) (order:Ordering):State:=(returnInstructions order).foldl execInstrBr state

theorem run_return (state:State) (order:Ordering)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*returnIndex order)):
    Runs Program.image state (returnEnd state order) 2 2:=by
  apply run_path (returnInstructions order) [returnIndex order,returnIndex order+1] state (by cases order <;> rfl)
  · intro i; cases order <;> fin_cases i <;> rfl
  · intro i; cases order <;> fin_cases i <;>
      simp [returnInstructions,returnIndex,execInstrBr,pc,MachineState.setPC]
  · intro i; cases order <;> fin_cases i <;> simp [returnIndex]
  · intro i; cases order <;> fin_cases i <;> rfl
  · intro i; cases order <;> fin_cases i <;> rfl

theorem returnEnd_result (state:State) (order:Ordering):
    (returnEnd state order).getReg .x10=orderWord order:=by
  cases order <;> simp [returnEnd,returnInstructions,orderWord,execInstrBr,MachineState.setReg,
    MachineState.setPC,MachineState.getReg,signExtend12]

theorem returnEnd_pc (state:State) (order:Ordering):
    (returnEnd state order).pc=state.getReg .x1 &&& ~~~(1#64):=by
  cases order <;> simp [returnEnd,returnInstructions,execInstrBr,MachineState.setReg,
    MachineState.setPC,MachineState.getReg,signExtend12]

theorem returnEnd_memory (state:State) (order:Ordering) (address:BitVec 64):
    (returnEnd state order).getMem address=state.getMem address:=by
  cases order <;> simp [returnEnd,returnInstructions,execInstrBr,MachineState.setReg,
    MachineState.setPC,MachineState.getMem]

theorem returnEnd_register_frame (state:State) (order:Ordering) (reg:Reg) (different:reg≠.x10):
    (returnEnd state order).getReg reg=state.getReg reg:=by
  cases order <;> simp [returnEnd,returnInstructions,execInstrBr,MachineState.setReg,
    MachineState.setPC,MachineState.getReg,different]

def readInstructions:List Instr:=
  [.BEQ .x5 .x0 56,.ADDI .x5 .x5 (-1),.SLLI .x6 .x5 3,.ADD .x7 .x11 .x6,
   .LD .x7 .x7 16,.ADD .x8 .x12 .x6,.LD .x8 .x8 16]
def readEnd (state:State):State:=readInstructions.foldl execInstrBr state

private theorem ordinary_ld (state:State) (rd rs:Reg) (offset:BitVec 12)
    (access:accessValid (state.getReg rs+signExtend12 offset) 8=true):
    ordinaryStep state (.base (.LD rd rs offset))=some (execInstrBr state (.LD rd rs offset)):=by
  change (if accessValid (state.getReg rs+signExtend12 offset) 8 then some _ else none)=_
  rw [access];rfl

theorem run_read (state:State) (count:Nat) (bounded:count+1≤256)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*570))
    (counter:state.getReg .x5=BitVec.ofNat 64 (count+1))
    (leftSafe:SlotSafe (state.getReg .x11)) (rightSafe:SlotSafe (state.getReg .x12)):
    Runs Program.image state (readEnd state) 7 7:=by
  have nonzero:state.regs .x5≠0#64:=by
    intro h; have h:=congrArg BitVec.toNat (counter.symm.trans h)
    change (count+1)%2^64=0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  have pred:BitVec.ofNat 64 (count+1)+signExtend12 (-1)=BitVec.ofNat 64 count:=by
    rw [BitVec.ofNat_add]; change BitVec.ofNat 64 count+1#64+(-1#64)=_
    simp [BitVec.add_assoc]
  have shift:(BitVec.ofNat 64 count <<< (3:Nat))=BitVec.ofNat 64 (8*count):=by
    rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_mul]
    change BitVec.ofNat 64 count*8#64=8#64*BitVec.ofNat 64 count
    exact BitVec.mul_comm _ _
  have rawCount:state.regs .x5=BitVec.ofNat 64 (count+1):=counter
  have left:=slotLimb_access leftSafe count (by change count<256;omega)
  have right:=slotLimb_access rightSafe count (by change count<256;omega)
  apply run_path readInstructions [570,571,572,573,574,575,576] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [readInstructions,execInstrBr,MachineState.getReg,
      MachineState.setPC,nonzero,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · have address:
          ((readInstructions.take 4).foldl execInstrBr state).getReg .x7+signExtend12 16=
          wordAddress (state.getReg .x11) (16+8*count):=by
        simp only [readInstructions,List.take,List.foldl_cons,List.foldl_nil]
        simp only [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
          beq_iff_eq,nonzero,reduceCtorEq,↓reduceIte]
        change (state.regs .x11+((state.regs .x5+signExtend12 (-1)) <<< (3:Nat)))+16#64=_
        rw [rawCount,pred,shift]
        simp only [wordAddress,BitVec.ofNat_add]
        change state.regs .x11+BitVec.ofNat 64 (8*count)+16#64=
          state.regs .x11+(16#64+BitVec.ofNat 64 (8*count))
        ac_rfl
      exact ordinary_ld _ .x7 .x7 16 (by rw [address,left])
    · rfl
    · have address:
          ((readInstructions.take 6).foldl execInstrBr state).getReg .x8+signExtend12 16=
          wordAddress (state.getReg .x12) (16+8*count):=by
        simp only [readInstructions,List.take,List.foldl_cons,List.foldl_nil]
        simp only [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
          beq_iff_eq,nonzero,reduceCtorEq,↓reduceIte]
        change (state.regs .x12+((state.regs .x5+signExtend12 (-1)) <<< (3:Nat)))+16#64=_
        rw [rawCount,pred,shift]
        simp only [wordAddress,BitVec.ofNat_add]
        change state.regs .x12+BitVec.ofNat 64 (8*count)+16#64=
          state.regs .x12+(16#64+BitVec.ofNat 64 (8*count))
        ac_rfl
      exact ordinary_ld _ .x8 .x8 16 (by rw [address,right])
  · intro i; fin_cases i <;> rfl

theorem readEnd_memory (state:State) (address:BitVec 64):
    (readEnd state).getMem address=state.getMem address:=by
  by_cases h:state.regs .x5=0#64 <;>
    simp [readEnd,readInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,h]

theorem readEnd_register_frame (state:State) (reg:Reg)
    (h5:reg≠.x5) (h6:reg≠.x6) (h7:reg≠.x7) (h8:reg≠.x8):
    (readEnd state).getReg reg=state.getReg reg:=by
  by_cases h:state.regs .x5=0#64 <;>
    simp [readEnd,readInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,h,h5,h6,h7,h8]

theorem readEnd_counter (state:State) (count:Nat)
    (counter:state.getReg .x5=BitVec.ofNat 64 (count+1)):
    (readEnd state).getReg .x5=BitVec.ofNat 64 count:=by
  have value:(readEnd state).getReg .x5=state.getReg .x5+(-1#64):=by
    by_cases h:state.regs .x5=0#64 <;>
      simp [readEnd,readInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,h,signExtend12]
  rw [value,counter,BitVec.ofNat_add]
  simp [BitVec.add_assoc]

theorem readEnd_values (state:State) (count:Nat)
    (counter:state.getReg .x5=BitVec.ofNat 64 (count+1)):
    (readEnd state).getReg .x7=state.getMem (limbAddress (state.getReg .x11) count) ∧
    (readEnd state).getReg .x8=state.getMem (limbAddress (state.getReg .x12) count):=by
  have word (reg:Reg) (hr:reg=.x7∨reg=.x8):
      (readEnd state).getReg reg=state.getMem ((state.getReg (if reg=.x7 then .x11 else .x12)+
        ((state.getReg .x5+(-1#64)) <<< (3:Nat)))+16#64):=by
    rcases hr with rfl|rfl <;> by_cases h:state.regs .x5=0#64 <;>
      simp [readEnd,readInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,MachineState.getMem,h,signExtend12] <;> rfl
  have address (base:BitVec 64):
      base+((state.getReg .x5+(-1#64)) <<< (3:Nat))+16#64=limbAddress base count:=by
    rw [counter,BitVec.ofNat_add]
    have add:BitVec.ofNat 64 count+1#64+(-1#64)=BitVec.ofNat 64 count:=by simp [BitVec.add_assoc]
    rw [add,BitVec.shiftLeft_eq_mul_twoPow]
    simp only [limbAddress,BitVec.ofNat_add,BitVec.ofNat_mul]
    change base+BitVec.ofNat 64 count*8#64+16#64=base+(16#64+8#64*BitVec.ofNat 64 count)
    rw [BitVec.mul_comm];ac_rfl
  constructor
  · rw [word .x7 (Or.inl rfl)];simpa using congrArg state.getMem (address (state.getReg .x11))
  · rw [word .x8 (Or.inr rfl)];simpa using congrArg state.getMem (address (state.getReg .x12))

theorem readEnd_pc (state:State) (count:Nat) (bound:count+1≤256)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*570))
    (counter:state.getReg .x5=BitVec.ofNat 64 (count+1)):
    (readEnd state).pc=BitVec.ofNat 64 (4096+4*577):=by
  have nonzero:state.regs .x5≠0#64:=by
    intro h;have h:=congrArg BitVec.toNat (counter.symm.trans h)
    change (count+1)%2^64=0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h;omega
  simp [readEnd,readInstructions,execInstrBr,MachineState.getReg,MachineState.setPC,nonzero,pc]

def branchInstructions (order:Ordering):List Instr:=match order with
  |.lt=>[.BLTU .x7 .x8 12,.ADDI .x10 .x0 (-1),.JALR .x0 .x1 0]
  |.gt=>[.BLTU .x7 .x8 12,.BLTU .x8 .x7 16,.ADDI .x10 .x0 1,.JALR .x0 .x1 0]
  |.eq=>[.BLTU .x7 .x8 12,.BLTU .x8 .x7 16,.JAL .x0 (-36)]
def branchPositions (order:Ordering):List Nat:=match order with
  |.lt=>[577,580,581]|.gt=>[577,578,582,583]|.eq=>[577,578,579]
def branchEnd (state:State) (order:Ordering):State:=(branchInstructions order).foldl execInstrBr state

theorem run_branch (state:State) (order:Ordering)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*577))
    (left:(state.getReg .x7).ult (state.getReg .x8)=(order==.lt))
    (right:(state.getReg .x8).ult (state.getReg .x7)=(order==.gt)):
    Runs Program.image state (branchEnd state order) (branchInstructions order).length
      (branchInstructions order).length:=by
  have hl:(state.regs .x7).ult (state.regs .x8)=(order==.lt):=left
  have hr:(state.regs .x8).ult (state.regs .x7)=(order==.gt):=right
  apply run_path (branchInstructions order) (branchPositions order) state (by cases order<;>rfl)
  · intro i;cases order<;>fin_cases i<;>rfl
  · intro i;cases order<;>fin_cases i<;>
      simp [branchInstructions,branchPositions,execInstrBr,MachineState.getReg,
        MachineState.setReg,MachineState.setPC,hl,hr,pc,signExtend13]
  · intro i;cases order<;>fin_cases i<;>simp [branchPositions]
  · intro i;cases order<;>fin_cases i<;>rfl
  · intro i;cases order<;>fin_cases i<;>rfl

theorem branchEnd_memory (state:State) (order:Ordering) (address:BitVec 64):
    (branchEnd state order).getMem address=state.getMem address:=by
  cases hl:(state.regs .x7).ult (state.regs .x8)<;>
    cases hr:(state.regs .x8).ult (state.regs .x7)<;>cases order<;>
    simp [branchEnd,branchInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,hl,hr]

theorem branchEnd_register_frame (state:State) (order:Ordering) (reg:Reg) (different:reg≠.x10):
    (branchEnd state order).getReg reg=state.getReg reg:=by
  cases hl:(state.regs .x7).ult (state.regs .x8)<;>
    cases hr:(state.regs .x8).ult (state.regs .x7)<;>cases order<;>
    simp [branchEnd,branchInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,hl,hr,different]

theorem branchEnd_result (state:State) (order:Ordering) (different:order≠.eq):
    (branchEnd state order).getReg .x10=orderWord order:=by
  cases hl:(state.regs .x7).ult (state.regs .x8)<;>
    cases hr:(state.regs .x8).ult (state.regs .x7)<;>cases order<;>
    simp_all [branchEnd,branchInstructions,orderWord,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,signExtend12]

theorem branchEnd_pc (state:State) (order:Ordering) (different:order≠.eq):
    (branchEnd state order).pc=state.getReg .x1 &&& ~~~(1#64):=by
  cases hl:(state.regs .x7).ult (state.regs .x8)<;>
    cases hr:(state.regs .x8).ult (state.regs .x7)<;>cases order<;>
    simp_all [branchEnd,branchInstructions,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,signExtend12]

theorem branchEnd_eq_pc (state:State)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*577))
    (left:(state.getReg .x7).ult (state.getReg .x8)=false)
    (right:(state.getReg .x8).ult (state.getReg .x7)=false):
    (branchEnd state .eq).pc=BitVec.ofNat 64 (4096+4*570):=by
  have hl:(state.regs .x7).ult (state.regs .x8)=false:=left
  have hr:(state.regs .x8).ult (state.regs .x7)=false:=right
  simp [branchEnd,branchInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend13,signExtend21,hl,hr,pc]

def Result (start finish:State) (first second:Nat):Prop:=
  finish.getReg .x10=compareWord first second ∧
  (∀address,finish.getMem address=start.getMem address) ∧
  (∀ (reg : Reg), reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 → finish.getReg reg = start.getReg reg) ∧
  finish.pc=start.getReg .x1 &&& ~~~(1#64)

theorem empty_loop (state:State) (pc:state.pc=BitVec.ofNat 64 (4096+4*570))
    (counter:state.getReg .x5=0#64):
    ∃finish,Runs Program.image state finish 3 3 ∧ Result state finish 0 0 ∧ finish.getReg .x5=0#64:=by
  let branch:=execInstrBr state (.BEQ .x5 .x0 56)
  have step:Runs Program.image state branch 1 1:=
    Runs.ordinary (fetch_fast Program.image state 570 (.base (.BEQ .x5 .x0 56)) (by decide) pc (by rfl)) (by rfl)
  have bpc:branch.pc=BitVec.ofNat 64 (4096+4*584):=by
    have raw:state.regs .x5=0#64:=counter
    simp [branch,execInstrBr,MachineState.getReg,MachineState.setPC,raw,pc,signExtend13]
  refine ⟨returnEnd branch .eq,step.thenDo (run_return branch .eq bpc),⟨?_,?_,?_,?_⟩,?_⟩
  · rw [returnEnd_result];rfl
  · intro address;rw [returnEnd_memory];exact beq_memory _ _ _ _ _
  · intro reg _ _ _ _ neq;rw [returnEnd_register_frame _ _ _ neq];exact beq_register _ _ _ _ _
  · rw [returnEnd_pc];congr 1;exact beq_register _ _ _ _ _
  · rw [returnEnd_register_frame _ _ _ (by decide),beq_register]
    exact counter

private theorem word_ult {a b:Nat}(ha:a<limbBase) (hb:b<limbBase):
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b)=decide (a<b):=by
  simp only [BitVec.ult,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by unfold limbBase at ha;omega),Nat.mod_eq_of_lt (by unfold limbBase at hb;omega)]

/-- In the equal-length case, comparison leaves the last tested limb index
in x5. Higher limbs of both operands are equal and need no subtraction. -/
structure CutResult (finish : State) (first second : List Nat) (steps cut : Nat) : Prop where
  within : cut ≤ first.length
  higher : first.drop cut = second.drop cut
  index : finish.getReg .x5 = BitVec.ofNat 64 (cut-1)
  equalCut : limbValue first = limbValue second → cut=0
  budget : steps ≤ 10 * (first.length-cut) + 11

/-- Compare equal-length (possibly noncanonical) magnitudes from their high
limbs. Every branch and load is checked against the concrete image. -/
theorem loop_compares (first second:List Nat) (state:State)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*570))
    (same:first.length=second.length) (bound:first.length≤256)
    (counter:state.getReg .x5=BitVec.ofNat 64 first.length)
    (lv:ValidLimbs first) (rv:ValidLimbs second)
    (ls:DigitsAt state (state.getReg .x11) first) (rs:DigitsAt state (state.getReg .x12) second)
    (lSafe:SlotSafe (state.getReg .x11)) (rSafe:SlotSafe (state.getReg .x12)):
    ∃finish steps cut,Runs Program.image state finish steps steps ∧ steps≤10*first.length+3 ∧
      Result state finish (limbValue first) (limbValue second) ∧ CutResult finish first second steps cut:=by
  induction first using List.reverseRecOn generalizing second state with
  |nil=>
    have se:second=[]:=List.length_eq_zero_iff.mp same.symm
    subst second
    obtain ⟨finish,run,result,finishedCounter⟩:=empty_loop state pc counter
    exact ⟨finish,3,0,run,by simp,result,⟨by simp,rfl,finishedCounter,fun _ => rfl,by simp⟩⟩
  |append_singleton first a ih=>
    cases second using List.reverseRecOn with
    |nil=>simp at same
    |append_singleton second b _=>
      have same':first.length=second.length:=by simpa using same
      have bound':first.length+1≤256:=by simpa using bound
      have count:state.getReg .x5=BitVec.ofNat 64 (first.length+1):=by simpa using counter
      let read:=readEnd state
      have readRun:=run_read state first.length bound' pc count lSafe rSafe
      have readPc:=readEnd_pc state first.length bound' pc count
      have left:read.getReg .x7=BitVec.ofNat 64 a:=by
        rw [(readEnd_values state first.length count).1]
        have h:=ls ⟨first.length,by simp⟩;simpa using h
      have right:read.getReg .x8=BitVec.ofNat 64 b:=by
        rw [(readEnd_values state first.length count).2,same']
        have h:=rs ⟨second.length,by simp⟩;simpa using h
      have ab:a<limbBase:=lv a (by simp)
      have bb:b<limbBase:=rv b (by simp)
      have lCompare:(read.getReg .x7).ult (read.getReg .x8)=decide (a<b):=by rw [left,right,word_ult ab bb]
      have rCompare:(read.getReg .x8).ult (read.getReg .x7)=decide (b<a):=by rw [left,right,word_ult bb ab]
      have regs (reg:Reg) (h5:reg≠.x5) (h6:reg≠.x6) (h7:reg≠.x7) (h8:reg≠.x8):
          read.getReg reg=state.getReg reg:=readEnd_register_frame state reg h5 h6 h7 h8
      have mem (address:BitVec 64):read.getMem address=state.getMem address:=readEnd_memory state address
      have lv':ValidLimbs first:=fun d hd=>lv d (by simp [hd])
      have rv':ValidLimbs second:=fun d hd=>rv d (by simp [hd])
      have comparison:=compare_snoc first second a b same' lv' rv'
      have finished (order:Ordering) (neq:order≠.eq)
          (lc:decide (a<b)=(order==.lt)) (rc:decide (b<a)=(order==.gt))
          (word:compareWord (limbValue (first++[a])) (limbValue (second++[b]))=orderWord order):
          ∃finish steps cut,Runs Program.image state finish steps steps ∧ steps≤10*(first++[a]).length+3 ∧
            Result state finish (limbValue (first++[a])) (limbValue (second++[b])) ∧
            CutResult finish (first++[a]) (second++[b]) steps cut:=by
        let finish:=branchEnd read order
        refine ⟨finish,7+(branchInstructions order).length,(first++[a]).length,readRun.thenDo
          (run_branch read order readPc (lCompare.trans lc) (rCompare.trans rc)),?_,⟨?_,?_,?_,?_⟩,?_⟩
        · cases order<;>simp_all only [branchInstructions,List.length_cons,List.length_nil,List.length_append,List.length_singleton]<;>omega
        · exact (branchEnd_result read order neq).trans word.symm
        · intro address;exact (branchEnd_memory read order address).trans (mem address)
        · intro reg h5 h6 h7 h8 h10
          exact (branchEnd_register_frame read order reg h10).trans (regs reg h5 h6 h7 h8)
        · rw [branchEnd_pc read order neq,regs .x1 (by decide) (by decide) (by decide) (by decide)]
        · refine ⟨le_rfl,?_,?_,?_,?_⟩
          · have lengths : (first++[a]).length=(second++[b]).length := same
            simp [lengths]
          · rw [branchEnd_register_frame read order .x5 (by decide),readEnd_counter state first.length count]
            simp
          · intro equal
            have impossible : orderWord order ≠ 0 := by cases order <;> simp_all [orderWord]
            have zero : compareWord (limbValue (first++[a])) (limbValue (second++[b])) = 0 := by
              simp [equal,compareWord]
            exact (impossible (word.symm.trans zero)).elim
          · cases order <;> simp_all [branchInstructions]
      by_cases less:a<b
      · apply finished .lt (by decide) (by simp [less]) (by simp;omega)
        simpa [less,orderWord] using comparison
      · by_cases greater:b<a
        · apply finished .gt (by decide) (by simp [less]) (by simp [greater])
          simpa [less,greater,orderWord] using comparison
        · have equal:a=b:=by omega
          have lc:(read.getReg .x7).ult (read.getReg .x8)=false:=by simp [lCompare,less]
          have rc:(read.getReg .x8).ult (read.getReg .x7)=false:=by simp [rCompare,greater]
          let next:=branchEnd read .eq
          have step:=readRun.thenDo (run_branch read .eq readPc lc rc)
          have nr (reg:Reg) (h5:reg≠.x5) (h6:reg≠.x6) (h7:reg≠.x7) (h8:reg≠.x8) (h10:reg≠.x10):
              next.getReg reg=state.getReg reg:=
            (branchEnd_register_frame read .eq reg h10).trans (regs reg h5 h6 h7 h8)
          have nm (address:BitVec 64):next.getMem address=state.getMem address:=
            (branchEnd_memory read .eq address).trans (mem address)
          have nx5:next.getReg .x5=BitVec.ofNat 64 first.length:=
            (branchEnd_register_frame read .eq .x5 (by decide)).trans (readEnd_counter state first.length count)
          have nls:DigitsAt next (next.getReg .x11) first:=by
            intro i;rw [nr .x11 (by decide) (by decide) (by decide) (by decide) (by decide),nm]
            exact ls.append_left i
          have nrs:DigitsAt next (next.getReg .x12) second:=by
            intro i;rw [nr .x12 (by decide) (by decide) (by decide) (by decide) (by decide),nm]
            exact rs.append_left i
          have nL:SlotSafe (next.getReg .x11):=by
            rw [nr .x11 (by decide) (by decide) (by decide) (by decide) (by decide)];exact lSafe
          have nR:SlotSafe (next.getReg .x12):=by
            rw [nr .x12 (by decide) (by decide) (by decide) (by decide) (by decide)];exact rSafe
          obtain ⟨finish,steps,cut,run,budget,result,detail⟩:=ih second next (branchEnd_eq_pc read readPc lc rc)
            same' (by omega) nx5 lv' rv' nls nrs nL nR
          refine ⟨finish,10+steps,cut,step.thenDo run,by simp at budget ⊢;omega,⟨?_,?_,?_,?_⟩,?_⟩
          · rw [result.1,comparison,if_neg less,if_neg greater]
          · intro address;exact (result.2.1 address).trans (nm address)
          · intro reg h5 h6 h7 h8 h10
            exact (result.2.2.1 reg h5 h6 h7 h8 h10).trans (nr reg h5 h6 h7 h8 h10)
          · simpa only [nr .x1 (by decide) (by decide) (by decide) (by decide) (by decide)] using result.2.2.2
          · have secondRoom := detail.within.trans same'.le
            refine ⟨by simp; omega,?_,detail.index,?_,?_⟩
            · rw [List.drop_append_of_le_length detail.within,List.drop_append_of_le_length secondRoom,
                detail.higher,equal]
            · intro sameValue
              apply detail.equalCut
              simp only [limbValue_append,same',equal] at sameValue
              omega
            · have prior := detail.budget
              simp only [List.length_append,List.length_singleton]
              omega
def dispatchInstructions (order:Ordering):List Instr:=match order with
  |.lt=>[.BLTU .x5 .x6 48,.ADDI .x10 .x0 (-1),.JALR .x0 .x1 0]
  |.gt=>[.BLTU .x5 .x6 48,.BLTU .x6 .x5 52,.ADDI .x10 .x0 1,.JALR .x0 .x1 0]
  |.eq=>[.BLTU .x5 .x6 48,.BLTU .x6 .x5 52]
def dispatchPositions (order:Ordering):List Nat:=match order with
  |.lt=>[568,580,581]|.gt=>[568,569,582,583]|.eq=>[568,569]
def dispatchEnd (state:State) (order:Ordering):State:=(dispatchInstructions order).foldl execInstrBr state

theorem run_dispatch (state:State) (order:Ordering)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*568))
    (left:(state.getReg .x5).ult (state.getReg .x6)=(order==.lt))
    (right:(state.getReg .x6).ult (state.getReg .x5)=(order==.gt)):
    Runs Program.image state (dispatchEnd state order) (dispatchInstructions order).length
      (dispatchInstructions order).length:=by
  have hl:(state.regs .x5).ult (state.regs .x6)=(order==.lt):=left
  have hr:(state.regs .x6).ult (state.regs .x5)=(order==.gt):=right
  apply run_path (dispatchInstructions order) (dispatchPositions order) state (by cases order<;>rfl)
  · intro i;cases order<;>fin_cases i<;>rfl
  · intro i;cases order<;>fin_cases i<;>
      simp [dispatchInstructions,dispatchPositions,execInstrBr,MachineState.getReg,
        MachineState.setReg,MachineState.setPC,hl,hr,pc,signExtend13]
  · intro i;cases order<;>fin_cases i<;>simp [dispatchPositions]
  · intro i;cases order<;>fin_cases i<;>rfl
  · intro i;cases order<;>fin_cases i<;>rfl

theorem dispatchEnd_memory (state:State) (order:Ordering) (address:BitVec 64):
    (dispatchEnd state order).getMem address=state.getMem address:=by
  cases hl:(state.regs .x5).ult (state.regs .x6)<;>
    cases hr:(state.regs .x6).ult (state.regs .x5)<;>cases order<;>
    simp [dispatchEnd,dispatchInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,hl,hr]

theorem dispatchEnd_register_frame (state:State) (order:Ordering) (reg:Reg) (different:reg≠.x10):
    (dispatchEnd state order).getReg reg=state.getReg reg:=by
  cases hl:(state.regs .x5).ult (state.regs .x6)<;>
    cases hr:(state.regs .x6).ult (state.regs .x5)<;>cases order<;>
    simp [dispatchEnd,dispatchInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,hl,hr,different]

theorem dispatchEnd_result (state:State) (order:Ordering) (different:order≠.eq):
    (dispatchEnd state order).getReg .x10=orderWord order:=by
  cases hl:(state.regs .x5).ult (state.regs .x6)<;>
    cases hr:(state.regs .x6).ult (state.regs .x5)<;>cases order<;>
    simp_all [dispatchEnd,dispatchInstructions,orderWord,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,signExtend12]

theorem dispatchEnd_pc (state:State) (order:Ordering) (different:order≠.eq):
    (dispatchEnd state order).pc=state.getReg .x1 &&& ~~~(1#64):=by
  cases hl:(state.regs .x5).ult (state.regs .x6)<;>
    cases hr:(state.regs .x6).ult (state.regs .x5)<;>cases order<;>
    simp_all [dispatchEnd,dispatchInstructions,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,signExtend12]

theorem dispatchEnd_eq_pc (state:State)
    (pc:state.pc=BitVec.ofNat 64 (4096+4*568))
    (left:(state.getReg .x5).ult (state.getReg .x6)=false)
    (right:(state.getReg .x6).ult (state.getReg .x5)=false):
    (dispatchEnd state .eq).pc=BitVec.ofNat 64 (4096+4*570):=by
  have hl:(state.regs .x5).ult (state.regs .x6)=false:=left
  have hr:(state.regs .x6).ult (state.regs .x5)=false:=right
  simp [dispatchEnd,dispatchInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend13,signExtend21,hl,hr,pc]

def loadInstructions : List Instr := [.LD .x5 .x11 8,.LD .x6 .x12 8]
def loadEnd (state : State) : State := loadInstructions.foldl execInstrBr state

theorem run_load (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*566))
    (left : SlotSafe (state.getReg .x11)) (right : SlotSafe (state.getReg .x12)) :
    Runs Program.image state (loadEnd state) 2 2 := by
  apply run_path loadInstructions [566,567] state rfl
  · intro i;fin_cases i<;>rfl
  · intro i;fin_cases i<;>simp [loadInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i;fin_cases i<;>decide
  · intro i;fin_cases i
    · exact ordinary_ld _ .x5 .x11 8 (slotWord_access left 1 (by decide))
    · apply ordinary_ld _ .x6 .x12 8
      simpa [loadInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
        MachineState.setPC,signExtend12,wordAddress] using slotWord_access right 1 (by decide)
  · intro i;fin_cases i<;>rfl

theorem loadEnd_fields (state : State) :
    (loadEnd state).getReg .x5=state.getMem (state.getReg .x11+8#64) ∧
    (loadEnd state).getReg .x6=state.getMem (state.getReg .x12+8#64) ∧
    (∀ address,(loadEnd state).getMem address=state.getMem address) ∧
    (∀ (reg : Reg), reg≠.x5 → reg≠.x6 → (loadEnd state).getReg reg=state.getReg reg) ∧
    (loadEnd state).pc=state.pc+8#64 := by
  simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,BitVec.add_assoc]
  intro reg h5 h6
  cases reg <;> simp_all

/-- Full canonical magnitude comparison. It reads but never modifies memory;
only x5,x6,x7,x8,a0 may change. -/
theorem run_compare_with_cut (state : State) (leftSign rightSign : Bool) (first second : List Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*Program.compare_absIndex))
    (left : Stores state (state.getReg .x11) leftSign first)
    (right : Stores state (state.getReg .x12) rightSign second)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ (if first.length = second.length then 10 * first.length + 7 else 7) ∧
      Result state finish (limbValue first) (limbValue second) ∧
      (first.length = second.length → ∃ cut, CutResult finish first second (steps-4) cut) := by
  let loaded:=loadEnd state
  have fields:=loadEnd_fields state
  have loadRun:=run_load state pc leftSafe rightSafe
  have lp:loaded.pc=BitVec.ofNat 64 (4096+4*568) := by rw [fields.2.2.2.2,pc];rfl
  have ll:loaded.getReg .x5=BitVec.ofNat 64 first.length:=fields.1.trans left.2.1
  have rl:loaded.getReg .x6=BitVec.ofNat 64 second.length:=fields.2.1.trans right.2.1
  have lb:first.length≤256:=left.2.2.1
  have rb:second.length≤256:=right.2.2.1
  have lc:(loaded.getReg .x5).ult (loaded.getReg .x6)=decide (first.length<second.length):=by
    rw [ll,rl,word_ult (by unfold limbBase;omega) (by unfold limbBase;omega)]
  have rc:(loaded.getReg .x6).ult (loaded.getReg .x5)=decide (second.length<first.length):=by
    rw [ll,rl,word_ult (by unfold limbBase;omega) (by unfold limbBase;omega)]
  have regs (reg:Reg) (h5:reg≠.x5) (h6:reg≠.x6):loaded.getReg reg=state.getReg reg:=fields.2.2.2.1 reg h5 h6
  have mem (address:BitVec 64):loaded.getMem address=state.getMem address:=fields.2.2.1 address
  have finished (order:Ordering) (neq:order≠.eq)
      (cl:decide (first.length<second.length)=(order==.lt))
      (cr:decide (second.length<first.length)=(order==.gt))
      (word:compareWord (limbValue first) (limbValue second)=orderWord order):
      ∃ finish steps,Runs Program.image state finish steps steps ∧
        steps ≤ 7 ∧ Result state finish (limbValue first) (limbValue second):=by
    let finish:=dispatchEnd loaded order
    refine ⟨finish,2+(dispatchInstructions order).length,
      loadRun.thenDo (run_dispatch loaded order lp (lc.trans cl) (rc.trans cr)),?_,?_,?_,?_,?_⟩
    · cases order<;>simp_all only [dispatchInstructions,List.length_cons,List.length_nil]<;>omega
    · exact (dispatchEnd_result loaded order neq).trans word.symm
    · intro address;exact (dispatchEnd_memory loaded order address).trans (mem address)
    · intro reg h5 h6 h7 h8 h10
      exact (dispatchEnd_register_frame loaded order reg h10).trans (regs reg h5 h6)
    · rw [dispatchEnd_pc loaded order neq,regs .x1 (by decide) (by decide)]
  by_cases shorter:first.length<second.length
  · have magnitude:=value_lt_of_length_lt first second left.2.2.2.1 right.2.2.2.2.2.1 shorter
    obtain ⟨finish,steps,run,cost,result⟩ :=
      finished .lt (by decide) (by simp [shorter]) (by simp;omega)
        (by simp [compareWord,orderWord,magnitude])
    exact ⟨finish,steps,run,by simpa [Nat.ne_of_lt shorter] using cost,result,by omega⟩
  · by_cases longer:second.length<first.length
    · have magnitude:=value_lt_of_length_lt second first right.2.2.2.1 left.2.2.2.2.2.1 longer
      obtain ⟨finish,steps,run,cost,result⟩ :=
        finished .gt (by decide) (by simp [shorter]) (by simp [longer])
          (by simp [compareWord,orderWord,magnitude,show ¬limbValue first < limbValue second from by omega])
      exact ⟨finish,steps,run,by simpa [Nat.ne_of_gt longer] using cost,result,by omega⟩
    · have equal:first.length=second.length:=by omega
      have cl:(loaded.getReg .x5).ult (loaded.getReg .x6)=false:=by simp [lc,shorter]
      have cr:(loaded.getReg .x6).ult (loaded.getReg .x5)=false:=by simp [rc,longer]
      let start:=dispatchEnd loaded .eq
      have enter:=loadRun.thenDo (run_dispatch loaded .eq lp cl cr)
      have sr (reg:Reg) (h5:reg≠.x5) (h6:reg≠.x6) (h10:reg≠.x10):start.getReg reg=state.getReg reg:=
        (dispatchEnd_register_frame loaded .eq reg h10).trans (regs reg h5 h6)
      have sm (address:BitVec 64):start.getMem address=state.getMem address:=
        (dispatchEnd_memory loaded .eq address).trans (mem address)
      have count:start.getReg .x5=BitVec.ofNat 64 first.length:=
        (dispatchEnd_register_frame loaded .eq .x5 (by decide)).trans ll
      have ls:DigitsAt start (start.getReg .x11) first:=by
        intro i;rw [sr .x11 (by decide) (by decide) (by decide),sm];exact left.2.2.2.2.2.2 i
      have rs:DigitsAt start (start.getReg .x12) second:=by
        intro i;rw [sr .x12 (by decide) (by decide) (by decide),sm];exact right.2.2.2.2.2.2 i
      have lsafe:SlotSafe (start.getReg .x11):=by rw [sr .x11 (by decide) (by decide) (by decide)];exact leftSafe
      have rsafe:SlotSafe (start.getReg .x12):=by rw [sr .x12 (by decide) (by decide) (by decide)];exact rightSafe
      obtain ⟨finish,steps,cut,run,budget,result,detail⟩:=loop_compares first second start
        (dispatchEnd_eq_pc loaded lp cl cr) equal lb count left.2.2.2.1 right.2.2.2.1 ls rs lsafe rsafe
      refine ⟨finish,4+steps,enter.thenDo run,by simp only [if_pos equal]; omega,⟨result.1,?_,?_,?_⟩,?_⟩
      · intro address;exact (result.2.1 address).trans (sm address)
      · intro reg h5 h6 h7 h8 h10
        exact (result.2.2.1 reg h5 h6 h7 h8 h10).trans (sr reg h5 h6 h10)
      · simpa only [sr .x1 (by decide) (by decide) (by decide)] using result.2.2.2
      · intro _
        exact ⟨cut,by simpa using detail⟩

theorem run_compare_with_cost (state : State) (leftSign rightSign : Bool) (first second : List Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*Program.compare_absIndex))
    (left : Stores state (state.getReg .x11) leftSign first)
    (right : Stores state (state.getReg .x12) rightSign second)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ (if first.length = second.length then 10 * first.length + 7 else 7) ∧
      Result state finish (limbValue first) (limbValue second) := by
  obtain ⟨finish,steps,run,budget,result,_⟩ :=
    run_compare_with_cut state leftSign rightSign first second pc left right leftSafe rightSafe
  exact ⟨finish,steps,run,budget,result⟩

theorem run_compare (state : State) (leftSign rightSign : Bool) (first second : List Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*Program.compare_absIndex))
    (left : Stores state (state.getReg .x11) leftSign first)
    (right : Stores state (state.getReg .x12) rightSign second)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps≤10*max first.length second.length+7 ∧
      Result state finish (limbValue first) (limbValue second) := by
  obtain ⟨finish, steps, run, cost, result⟩ :=
    run_compare_with_cost state leftSign rightSign first second pc left right leftSafe rightSafe
  refine ⟨finish, steps, run, ?_, result⟩
  split at cost <;> omega

end HermiteSVP.RiscvCandidate.ProgramCompare
