import RiscvCandidate.MainExecution
import RiscvCandidate.ProgramAddSubCallable
import RiscvCandidate.ProgramMulCall
import RiscvCandidate.ProgramDivCall

/-! Integer-valued wrappers for the proved concrete arithmetic calls. No abstract
arithmetic operation is admitted: every wrapper concludes Runs for Program.image. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramFrame144
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure IntegerCallResult (start finish : State) (value : Int) : Prop where
  stored : StoresInt finish (start.getReg .x10) value
  pc : finish.pc=start.getReg .x1 &&& ~~~(1#64)
  sp : finish.getReg .x2=start.getReg .x2
  saved : ∀ i : Fin 17,finish.getReg (savedReg i.val)=start.getReg (savedReg i.val)
  memory : ∀ address,(∀ offset<4096,address≠wordAddress (start.getReg .x10) offset) →
    (∀ i<17,address≠wordAddress (frameBase start) (8*i)) → finish.getMem address=start.getMem address

theorem IntegerCallResult.frame {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) (address : BitVec 64)
    (safe : SlotSafe address) (destSafe : SlotSafe (start.getReg .x10))
    (apart : SlotsDisjoint address (start.getReg .x10))
    (stackSafe : RegionSafe (frameBase start) 144)
    (stackApart : RegionsDisjoint address 4096 (frameBase start) 144) :
    SlotMemoryEq start finish address := by
  intro offset inside
  apply result.memory
  · intro target targetInside
    exact wordAddress_separate safe destSafe apart offset target inside targetInside
  · intro i hi
    exact wordAddress_separate safe stackSafe stackApart offset (8*i) inside (by omega)

theorem IntegerCallResult.register {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) (reg : Reg)
    (saved : reg=.x1 ∨ reg=.x2 ∨ reg=.x16 ∨ reg=.x17 ∨ reg=.x18 ∨ reg=.x19 ∨ reg=.x20 ∨
      reg=.x21 ∨ reg=.x22 ∨ reg=.x23 ∨ reg=.x24 ∨ reg=.x25 ∨ reg=.x26 ∨ reg=.x27 ∨
      reg=.x28 ∨ reg=.x29 ∨ reg=.x30 ∨ reg=.x31) : finish.getReg reg=start.getReg reg := by
  rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg
  · exact result.saved 0
  · exact result.sp
  · exact result.saved 1
  · exact result.saved 2
  · exact result.saved 3
  · exact result.saved 4
  · exact result.saved 5
  · exact result.saved 6
  · exact result.saved 7
  · exact result.saved 8
  · exact result.saved 9
  · exact result.saved 10
  · exact result.saved 11
  · exact result.saved 12
  · exact result.saved 13
  · exact result.saved 14
  · exact result.saved 15
  · exact result.saved 16

/-- The copy subroutine reads and writes only the used limbs. -/
def copyCallBudget (valueBits : Nat) : Nat := 8 + 6 * (valueBits/32+1)

private theorem run_copy_int_with_length (state : State) (value : Int)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*520))
    (stored : StoresInt state (state.getReg .x11) value)
    (sourceSafe : SlotSafe (state.getReg .x11)) (destSafe : SlotSafe (state.getReg .x10))
    (apart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (limbCap : Nat) (fits : ∀ sign digits, Stores state (state.getReg .x11) sign digits →
      signedLimbValue sign digits = value → digits.length ≤ limbCap) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps ≤ 8 + 6 * limbCap ∧ IntegerCallResult state finish value := by
  obtain ⟨sign,digits,stored,valueEq⟩:=stored
  refine ⟨copyEnd state digits.length,8+6*digits.length,run_copy_stored state sign digits pc stored sourceSafe destSafe,
    ?_,⟨?_,copyEnd_pc _ _,copyEnd_registers _ _ .x2 (by decide) (by decide) (by decide) (by decide),?_,?_⟩⟩
  · have bound := fits sign digits stored valueEq
    omega
  · exact ⟨sign,digits,copyEnd_stores state sign digits stored sourceSafe destSafe apart,valueEq⟩
  · intro i
    apply copyEnd_registers <;> fin_cases i <;> decide
  · intro address outside stack
    apply copyEnd_memory_frame
    · simpa only [wordAddress,BitVec.add_zero] using outside 0 (by decide)
    · exact outside 8 (by decide)
    · intro i hi
      exact outside (16+8*i) (by have bound : digits.length≤256 := stored.2.2.1;omega)

theorem run_copy_int_bounded (state : State) (value : Int) (valueBits : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*520))
    (stored : StoresInt state (state.getReg .x11) value)
    (sourceSafe : SlotSafe (state.getReg .x11)) (destSafe : SlotSafe (state.getReg .x10))
    (valueBound : value.natAbs ≤ 2^valueBits)
    (apart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10)) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps ≤ copyCallBudget valueBits ∧ IntegerCallResult state finish value := by
  apply run_copy_int_with_length state value pc stored sourceSafe destSafe apart (valueBits/32+1)
  intro sign digits actual equal
  exact LimbCapacity.stored_length_le state _ sign digits valueBits actual (by rwa [equal])

theorem run_copy_int (state : State) (value : Int)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*520))
    (stored : StoresInt state (state.getReg .x11) value)
    (sourceSafe : SlotSafe (state.getReg .x11)) (destSafe : SlotSafe (state.getReg .x10))
    (apart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10)) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps≤1544 ∧ IntegerCallResult state finish value := by
  apply run_copy_int_with_length state value pc stored sourceSafe destSafe apart 256
  intro sign digits actual _
  exact actual.2.2.1

theorem run_zero_int (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*517))
    (destSafe : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (zeroEnd state) 3 3 ∧ IntegerCallResult state (zeroEnd state) 0 := by
  refine ⟨run_zero state pc ?_ ?_,⟨⟨false,[],zeroEnd_stores state,rfl⟩,zeroEnd_pc state,
    zeroEnd_registers _ _,fun i=>zeroEnd_registers _ _,?_⟩⟩
  · simpa only [wordAddress,Nat.mul_zero,BitVec.add_zero] using slotWord_access destSafe 0 (by decide)
  · exact slotWord_access destSafe 1 (by decide)
  · intro address outside stack
    rw [zeroEnd_memory]
    have sign : address≠state.getReg .x10 := by
      simpa only [wordAddress,BitVec.add_zero] using outside 0 (by decide)
    have length : address≠state.getReg .x10+8 := outside 8 (by decide)
    simp only [length,sign,or_self,ite_false]

/-- Signed addition/subtraction is linear in the larger canonical operand. -/
def addSubCallBudget (operandBits : Nat) : Nat :=
  14 * (operandBits/32+1) + 53

theorem run_addsub_int (state : State) (left right : Int) (subtract : Bool) (operandBits : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*ProgramAddSub.entryIndex subtract))
    (leftStored : StoresInt state (state.getReg .x11) left)
    (rightStored : StoresInt state (state.getReg .x12) right)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftApart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightApart : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.natAbs≤2^operandBits) (rightBound : right.natAbs≤2^operandBits)
    (capacity : operandBits / 32 + 1 < 256)
    (stackSafe : RegionSafe (frameBase state) 144)
    (leftStack : RegionsDisjoint (state.getReg .x11) 4096 (frameBase state) 144)
    (rightStack : RegionsDisjoint (state.getReg .x12) 4096 (frameBase state) 144)
    (destStack : RegionsDisjoint (state.getReg .x10) 4096 (frameBase state) 144) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps ≤ addSubCallBudget operandBits ∧
      IntegerCallResult state finish (if subtract then left-right else left+right) := by
  obtain ⟨ls,ld,lsStored,lsEq⟩:=leftStored
  obtain ⟨rs,rd,rsStored,rsEq⟩:=rightStored
  have llen : ld.length ≤ operandBits/32+1 := LimbCapacity.stored_length_le state _ ls ld operandBits lsStored (by rwa [lsEq])
  have rlen : rd.length ≤ operandBits/32+1 := LimbCapacity.stored_length_le state _ rs rd operandBits rsStored (by rwa [rsEq])
  obtain ⟨finish,steps,run,bound,result⟩:=ProgramAddSub.run_callable state ls rs subtract ld rd pc
    lsStored rsStored leftSafe rightSafe destSafe leftApart rightApart (by omega) (by omega)
    stackSafe leftStack rightStack destStack
  refine ⟨finish,steps,run,?_,⟨?_,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2⟩⟩
  · have maxBound : max ld.length rd.length ≤ operandBits/32+1 := max_le llen rlen
    unfold addSubCallBudget
    unfold ProgramAddSub.callCycles at bound
    omega
  · obtain ⟨sign,digits,stored,equal,_⟩:=result.1
    refine ⟨sign,digits,stored,?_⟩
    rw [equal]
    simp only [ProgramAddSub.signedResultValue,lsEq,rsEq]
    cases subtract <;> simp [sub_eq_add_neg]

theorem run_mul_int (state : State) (left right : Int) (leftBits rightBits : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*707))
    (leftStored : StoresInt state (state.getReg .x11) left)
    (rightStored : StoresInt state (state.getReg .x12) right)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftApart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightApart : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.natAbs≤2^leftBits) (rightBound : right.natAbs≤2^rightBits)
    (capacity : leftBits/32+1+(rightBits/32+1)≤256)
    (stackSafe : RegionSafe (frameBase state) 144)
    (leftStack : RegionsDisjoint (state.getReg .x11) 4096 (frameBase state) 144)
    (rightStack : RegionsDisjoint (state.getReg .x12) 4096 (frameBase state) 144)
    (destStack : RegionsDisjoint (state.getReg .x10) 4096 (frameBase state) 144) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramMul.multiplicationCallBudget (leftBits/32+1) (rightBits/32+1) ∧
      IntegerCallResult state finish (left*right) := by
  obtain ⟨ls,ld,lsStored,lsEq⟩:=leftStored
  obtain ⟨rs,rd,rsStored,rsEq⟩:=rightStored
  have llen:=LimbCapacity.stored_length_le state _ ls ld leftBits lsStored (by rwa [lsEq])
  have rlen:=LimbCapacity.stored_length_le state _ rs rd rightBits rsStored (by rwa [rsEq])
  obtain ⟨finish,steps,cycles,run,bound,result⟩:=ProgramMul.run_mul state ls rs ld rd pc (by change ld.length+rd.length≤256;omega)
    destSafe leftSafe rightSafe leftApart rightApart stackSafe destStack.symm leftStack.symm rightStack.symm lsStored rsStored
  refine ⟨finish,steps,cycles,run,bound.trans
    (ProgramMul.multiplicationCallBudget_mono llen rlen),⟨?_,result.pc,result.sp,result.saved,result.frame⟩⟩
  obtain ⟨sign,digits,stored,equal,_⟩:=result.stored
  refine ⟨sign,digits,stored,?_⟩
  rwa [lsEq,rsEq] at equal

theorem run_addsub_intDirect (state : State) (left right : Int) (subtract : Bool) (operandBits : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*1712))
    (flag : state.getReg .x13 = ProgramAddSubFrame.signWord subtract)
    (leftStored : StoresInt state (state.getReg .x11) left)
    (rightStored : StoresInt state (state.getReg .x12) right)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftApart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightApart : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.natAbs≤2^operandBits) (rightBound : right.natAbs≤2^operandBits)
    (capacity : operandBits / 32 + 1 < 256)
    (stackSafe : RegionSafe (frameBase state) 144)
    (leftStack : RegionsDisjoint (state.getReg .x11) 4096 (frameBase state) 144)
    (rightStack : RegionsDisjoint (state.getReg .x12) 4096 (frameBase state) 144)
    (destStack : RegionsDisjoint (state.getReg .x10) 4096 (frameBase state) 144) :
    ∃ finish steps,Runs Program.image state finish steps steps ∧ steps + 2 ≤ addSubCallBudget operandBits ∧
      IntegerCallResult state finish (if subtract then left-right else left+right) := by
  obtain ⟨ls,ld,lsStored,lsEq⟩:=leftStored
  obtain ⟨rs,rd,rsStored,rsEq⟩:=rightStored
  have llen : ld.length ≤ operandBits/32+1 := LimbCapacity.stored_length_le state _ ls ld operandBits lsStored (by rwa [lsEq])
  have rlen : rd.length ≤ operandBits/32+1 := LimbCapacity.stored_length_le state _ rs rd operandBits rsStored (by rwa [rsEq])
  obtain ⟨finish,steps,run,bound,result⟩:=ProgramAddSub.run_direct state ls rs subtract ld rd pc flag
    lsStored rsStored leftSafe rightSafe destSafe leftApart rightApart (by omega) (by omega)
  refine ⟨finish,steps,run,?_,⟨?_,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2⟩⟩
  · have maxBound : max ld.length rd.length ≤ operandBits/32+1 := max_le llen rlen
    unfold addSubCallBudget
    unfold ProgramAddSub.callCycles at bound
    omega
  · obtain ⟨sign,digits,stored,equal,_⟩:=result.1
    refine ⟨sign,digits,stored,?_⟩
    rw [equal]
    simp only [ProgramAddSub.signedResultValue,lsEq,rsEq]
    cases subtract <;> simp [sub_eq_add_neg]

theorem run_mul_intDirect (state : State) (left right : Int) (leftBits rightBits : Nat)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*2436))
    (leftStored : StoresInt state (state.getReg .x11) left)
    (rightStored : StoresInt state (state.getReg .x12) right)
    (leftSafe : SlotSafe (state.getReg .x11)) (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftApart : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightApart : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.natAbs≤2^leftBits) (rightBound : right.natAbs≤2^rightBits)
    (capacity : leftBits/32+1+(rightBits/32+1)≤256)
    (stackSafe : RegionSafe (frameBase state) 144)
    (leftStack : RegionsDisjoint (state.getReg .x11) 4096 (frameBase state) 144)
    (rightStack : RegionsDisjoint (state.getReg .x12) 4096 (frameBase state) 144)
    (destStack : RegionsDisjoint (state.getReg .x10) 4096 (frameBase state) 144) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles + 1 ≤ ProgramMul.multiplicationCallBudget (leftBits/32+1) (rightBits/32+1) ∧
      IntegerCallResult state finish (left*right) := by
  obtain ⟨ls,ld,lsStored,lsEq⟩:=leftStored
  obtain ⟨rs,rd,rsStored,rsEq⟩:=rightStored
  have llen:=LimbCapacity.stored_length_le state _ ls ld leftBits lsStored (by rwa [lsEq])
  have rlen:=LimbCapacity.stored_length_le state _ rs rd rightBits rsStored (by rwa [rsEq])
  obtain ⟨finish,steps,cycles,run,bound,result⟩:=ProgramMul.run_mulDirect state ls rs ld rd pc (by change ld.length+rd.length≤256;omega)
    destSafe leftSafe rightSafe leftApart rightApart lsStored rsStored
  refine ⟨finish,steps,cycles,run,bound.trans
    (ProgramMul.multiplicationCallBudget_mono llen rlen),⟨?_,result.pc,result.sp,result.saved,result.frame⟩⟩
  obtain ⟨sign,digits,stored,equal,_⟩:=result.stored
  refine ⟨sign,digits,stored,?_⟩
  rwa [lsEq,rsEq] at equal

theorem StoresInt.positive_headers {state : State} {address : BitVec 64} {value : Int}
    (stored : StoresInt state address value) (positive : 0<value) :
    state.getMem address=0#64 ∧ state.getMem (address+8#64)≠0#64 := by
  obtain ⟨sign,digits,stored,valueEq⟩:=stored
  have signFalse : sign=false := by
    cases sign with
    | false => rfl
    | true => simp only [signedLimbValue,ite_true] at valueEq;omega
  constructor
  · have header : state.getMem address=(if sign then 1#64 else 0#64) := stored.1
    simpa only [signFalse,Bool.false_eq_true,ite_false] using header
  · have header : state.getMem (address+8#64)=BitVec.ofNat 64 digits.length := stored.2.1
    rw [header]
    intro zero
    have count:=congrArg BitVec.toNat zero
    have bound : digits.length≤256 := stored.2.2.1
    change digits.length%2^64=0 at count
    rw [Nat.mod_eq_of_lt (by omega)] at count
    have empty : digits=[] := List.eq_nil_of_length_eq_zero count
    simp only [empty,signedLimbValue,limbValue,Int.natCast_zero,neg_zero,ite_self] at valueEq
    omega

theorem StoresInt.positive_representation {state : State} {address : BitVec 64} {value : Int}
    (stored : StoresInt state address value) (positive : 0 < value) :
    ∃ digits, Stores state address false digits ∧ (limbValue digits : Int) = value := by
  obtain ⟨sign,digits,stored,valueEq⟩ := stored
  have signFalse : sign = false := by
    cases sign with
    | false => rfl
    | true => simp only [signedLimbValue,ite_true] at valueEq; omega
  subst sign
  exact ⟨digits,stored,valueEq⟩

theorem StoresInt.one_stored {state : State} {address : BitVec 64}
    (stored : StoresInt state address 1) : Stores state address false [1] := by
  obtain ⟨digits,stored,value⟩ := stored.positive_representation (by decide)
  have count := LimbCapacity.length_le_of_le_pow digits 0 stored.2.2.2.2.2.1 (by omega)
  cases digits with
  | nil => simp [limbValue] at value
  | cons first rest =>
    have empty : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at count
      omega
    subst rest
    simp only [limbValue,Nat.mul_zero,Nat.add_zero] at value
    have firstOne : first = 1 := by omega
    simpa only [firstOne] using stored

structure DivisionCallResult (start finish : State) (value : Int) : Prop where
  stored : StoresInt finish (start.getReg .x10) value
  pc : finish.pc=start.getReg .x1 &&& ~~~(1#64)
  sp : finish.getReg .x2=start.getReg .x2
  saved : ∀ i : Fin 17,finish.getReg (savedReg i.val)=start.getReg (savedReg i.val)
  memory : ∀ address, ProgramDivBody.OutsideSlot address (start.getReg .x10) →
    ProgramDivBody.OutsideSlot address ProgramDiv.remainderAddress →
    ProgramDivBody.OutsideSlot address ProgramDiv.scratchAddress →
    ProgramDiv.OutsideCallStack start address → finish.getMem address=start.getMem address

theorem DivisionCallResult.frame {start finish : State} {value : Int}
    (result : DivisionCallResult start finish value) (address : BitVec 64)
    (safe : SlotSafe address) (layout : ProgramDiv.CallLayout start)
    (destApart : SlotsDisjoint address (start.getReg .x10))
    (remainderApart : SlotsDisjoint address ProgramDiv.remainderAddress)
    (scratchApart : SlotsDisjoint address ProgramDiv.scratchAddress)
    (stackApart : RegionsDisjoint address 4096 (ProgramDiv.callFrameBase start) 288) :
    SlotMemoryEq start finish address := by
  intro offset inside
  apply result.memory
  · exact ProgramDivBody.outside_of_disjoint safe (layout.safe .quotient) destApart offset inside
  · exact ProgramDivBody.outside_of_disjoint safe (layout.safe .remainder) remainderApart offset inside
  · exact ProgramDivBody.outside_of_disjoint safe (layout.safe .scratch) scratchApart offset inside
  · exact ProgramDivBody.outside_of_disjoint safe layout.stackSafe stackApart offset inside

theorem DivisionCallResult.register {start finish : State} {value : Int}
    (result : DivisionCallResult start finish value) (reg : Reg)
    (saved : reg=.x1 ∨ reg=.x2 ∨ reg=.x16 ∨ reg=.x17 ∨ reg=.x18 ∨ reg=.x19 ∨ reg=.x20 ∨
      reg=.x21 ∨ reg=.x22 ∨ reg=.x23 ∨ reg=.x24 ∨ reg=.x25 ∨ reg=.x26 ∨ reg=.x27 ∨
      reg=.x28 ∨ reg=.x29 ∨ reg=.x30 ∨ reg=.x31) : finish.getReg reg=start.getReg reg := by
  rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg
  · exact result.saved 0
  · exact result.sp
  · exact result.saved 1
  · exact result.saved 2
  · exact result.saved 3
  · exact result.saved 4
  · exact result.saved 5
  · exact result.saved 6
  · exact result.saved 7
  · exact result.saved 8
  · exact result.saved 9
  · exact result.saved 10
  · exact result.saved 11
  · exact result.saved 12
  · exact result.saved 13
  · exact result.saved 14
  · exact result.saved 15
  · exact result.saved 16

theorem IntegerCallResult.enlargeFrame {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) : DivisionCallResult start finish value := by
  refine ⟨result.stored,result.pc,result.sp,result.saved,?_⟩
  intro address destination _ _ stack
  apply result.memory address destination
  intro i hi
  exact ProgramDiv.outsideOuterFrame start address stack (8*i) (by omega)

theorem run_div_int (state : State) (numerator divisor : Int)
    (numeratorBits divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096+4*836))
    (numeratorStored : StoresInt state (state.getReg .x11) numerator)
    (divisorStored : StoresInt state (state.getReg .x12) divisor)
    (oneStored : StoresInt state ProgramDiv.oneAddress 1)
    (numeratorBound : numerator.natAbs ≤ 2^numeratorBits)
    (divisorBound : divisor.natAbs ≤ 2^divisorBits)
    (quotientBound : numerator.natAbs / divisor.natAbs ≤ 2^quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506) (positive : 0 < divisor)
    (layout : ProgramDiv.CallLayout state) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles≤ ProgramDiv.divisionCallBudgetWithQuotient numeratorBits divisorBits quotientBits ∧
      DivisionCallResult state finish (numerator/divisor) := by
  obtain ⟨sign,digits,stored,value⟩ := numeratorStored
  obtain ⟨divisorDigits,divisorStored,divisorValue⟩ := divisorStored.positive_representation positive
  obtain ⟨finish,steps,cycles,run,cost,result⟩ := ProgramDiv.run_callable state sign digits divisorDigits numeratorBits divisorBits quotientBits pc
    stored divisorStored oneStored.one_stored
    (by simpa only [← value,signedLimbValue_natAbs] using numeratorBound)
    (by simpa only [← divisorValue,Int.natAbs_natCast] using divisorBound)
    (by simpa only [← value, ← divisorValue,signedLimbValue_natAbs,Int.natAbs_natCast] using quotientBound)
    numRoom denRoom (by omega) layout
  refine ⟨finish,steps,cycles,run,cost,⟨?_,result.pc,result.sp,result.saved,result.memory⟩⟩
  obtain ⟨outSign,outDigits,outStored,outValue⟩ := result.output
  exact ⟨outSign,outDigits,outStored,by simpa only [value,divisorValue] using outValue⟩

end HermiteSVP.RiscvCandidate.MainExecution
