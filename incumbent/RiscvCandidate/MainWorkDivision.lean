import RiscvCandidate.MainWorkCalls

/-! The main-program division call and its two additional scratch slots. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramFrame144
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem mainDivisionStack_safe (state : State)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    RegionSafe (ProgramDiv.callFrameBase state) 288 := by
  unfold ProgramDiv.callFrameBase
  rw [sp]
  unfold RegionSafe
  decide
theorem workSlot_divisionStack (state : State) (index : Nat) (inside : index < 288)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    RegionsDisjoint (workSlot index) 4096 (ProgramDiv.callFrameBase state) 288 := by
  unfold RegionsDisjoint
  rw [workSlot_toNat index inside]
  left
  unfold ProgramDiv.callFrameBase
  rw [sp]
  change 1048576 + 4096 * index + 4096 ≤ 50331360
  omega

theorem divisionRemainder_work : ProgramDiv.remainderAddress = workSlot 280 := rfl
theorem divisionScratch_work : ProgramDiv.scratchAddress = workSlot 281 := rfl
theorem divisionOne_work : ProgramDiv.oneAddress = workSlot 282 := rfl

def divisionWorkIndex (destination numerator divisor : Nat) : ProgramDiv.CallSlot → Nat
  | .quotient => destination
  | .numerator => numerator
  | .divisor => divisor
  | .remainder => 280
  | .scratch => 281
  | .one => 282
theorem divisionCallAddress_work (state : State) (destination numerator divisor : Nat)
    (dest : state.getReg .x10 = workSlot destination)
    (num : state.getReg .x11 = workSlot numerator)
    (den : state.getReg .x12 = workSlot divisor) (slot : ProgramDiv.CallSlot) :
    ProgramDiv.callAddress state slot = workSlot (divisionWorkIndex destination numerator divisor slot) := by
  cases slot with
  | quotient => exact dest
  | numerator => exact num
  | divisor => exact den
  | remainder => exact divisionRemainder_work
  | scratch => exact divisionScratch_work
  | one => exact divisionOne_work

theorem workDivisionLayout (state : State) (destination numerator divisor : Nat)
    (dest : state.getReg .x10 = workSlot destination)
    (num : state.getReg .x11 = workSlot numerator)
    (den : state.getReg .x12 = workSlot divisor)
    (hd : destination < 280) (hn : numerator < 280) (hv : divisor < 280)
    (dn : destination ≠ numerator) (dv : destination ≠ divisor)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) : ProgramDiv.CallLayout state := by
  have inside (slot : ProgramDiv.CallSlot) :
      divisionWorkIndex destination numerator divisor slot < 288 := by
    cases slot <;> simp only [divisionWorkIndex] <;> omega
  refine ⟨?_, ?_, mainDivisionStack_safe state sp, ?_⟩
  · intro slot
    rw [divisionCallAddress_work state destination numerator divisor dest num den slot]
    exact workSlot_safe _ (inside slot)
  · intro first second written different
    rw [divisionCallAddress_work state destination numerator divisor dest num den first,
      divisionCallAddress_work state destination numerator divisor dest num den second]
    apply workSlot_disjoint _ _ (inside first) (inside second)
    cases first <;> cases second <;>
      simp_all [ProgramDiv.CallSlot.written, divisionWorkIndex] <;> omega
  · intro slot
    rw [divisionCallAddress_work state destination numerator divisor dest num den slot]
    exact workSlot_divisionStack state _ (inside slot) sp

theorem DivisionCallResult.main {start finish : State} {value : Int}
    (result : DivisionCallResult start finish value) : MainPreserved start finish := by
  intro reg saved
  exact result.register reg (Or.inr saved)

theorem DivisionCallResult.workFrame {start finish : State} {value : Int}
    (result : DivisionCallResult start finish value) (layout : ProgramDiv.CallLayout start)
    (destination index : Nat) (dest : start.getReg .x10 = workSlot destination)
    (hd : destination < 288) (hi : index < 288) (different : index ≠ destination)
    (notRemainder : index ≠ 280) (notScratch : index ≠ 281)
    (sp : start.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    SlotMemoryEq start finish (workSlot index) := by
  apply result.frame _ (workSlot_safe index hi) layout
  · rw [dest]; exact workSlot_disjoint index destination hi hd different
  · rw [divisionRemainder_work]; exact workSlot_disjoint index 280 hi (by decide) notRemainder
  · rw [divisionScratch_work]; exact workSlot_disjoint index 281 hi (by decide) notScratch
  · exact workSlot_divisionStack start index hi sp

theorem DivisionCallResult.effect {start finish : State} {value : Int}
    (result : DivisionCallResult start finish value) (layout : ProgramDiv.CallLayout start)
    (destination : Nat) (dest : start.getReg .x10 = workSlot destination) (hd : destination < 288)
    (sp : start.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    WorkEffect start finish [destination,280,281] := by
  refine ⟨result.main, ?_⟩
  intro index inside outside
  have different : index ≠ destination ∧ index ≠ 280 ∧ index ≠ 281 := by simpa using outside
  exact result.workFrame layout destination index dest hd inside different.1 different.2.1 different.2.2 sp

structure WorkDivisionResult (start finish : State) (destination : Nat) (value : Int) : Prop where
  stored : StoresInt finish (workSlot destination) value
  pc : finish.pc = start.getReg .x1 &&& ~~~(1#64)
  effect : WorkEffect start finish [destination,280,281]

theorem run_workDivWithQuotient (state : State) (dest num den : Nat) (numerator divisor : Int)
    (numeratorBits divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836))
    (destination : state.getReg .x10 = workSlot dest)
    (numPointer : state.getReg .x11 = workSlot num)
    (denPointer : state.getReg .x12 = workSlot den)
    (numStored : StoresInt state (workSlot num) numerator)
    (denStored : StoresInt state (workSlot den) divisor)
    (oneStored : StoresInt state (workSlot 282) 1)
    (hd : dest < 280) (hn : num < 280) (hv : den < 280)
    (numApart : dest ≠ num) (denApart : dest ≠ den)
    (numBound : numerator.natAbs ≤ 2^numeratorBits) (denBound : divisor.natAbs ≤ 2^divisorBits)
    (quotientBound : numerator.natAbs / divisor.natAbs ≤ 2^quotientBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506)
    (positive : 0 < divisor)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramDiv.divisionCallBudgetWithQuotient numeratorBits divisorBits quotientBits ∧
      WorkDivisionResult state finish dest (numerator/divisor) := by
  have layout := workDivisionLayout state dest num den destination numPointer denPointer hd hn hv numApart denApart sp
  obtain ⟨finish,steps,cycles,run,cost,result⟩ := run_div_int state numerator divisor numeratorBits divisorBits quotientBits pc
    (by rwa [numPointer]) (by rwa [denPointer])
    (by simpa only [divisionOne_work] using oneStored) numBound denBound quotientBound numRoom denRoom positive layout
  exact ⟨finish,steps,cycles,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect layout dest destination (by omega) sp⟩⟩

theorem run_workDiv (state : State) (dest num den : Nat) (numerator divisor : Int)
    (numeratorBits divisorBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 836))
    (destination : state.getReg .x10 = workSlot dest)
    (numPointer : state.getReg .x11 = workSlot num)
    (denPointer : state.getReg .x12 = workSlot den)
    (numStored : StoresInt state (workSlot num) numerator)
    (denStored : StoresInt state (workSlot den) divisor)
    (oneStored : StoresInt state (workSlot 282) 1)
    (hd : dest < 280) (hn : num < 280) (hv : den < 280)
    (numApart : dest ≠ num) (denApart : dest ≠ den)
    (numBound : numerator.natAbs ≤ 2^numeratorBits) (denBound : divisor.natAbs ≤ 2^divisorBits)
    (numRoom : numeratorBits ≤ 5506) (denRoom : divisorBits ≤ 5506)
    (positive : 0 < divisor)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramDiv.divisionCallBudget numeratorBits divisorBits ∧
      WorkDivisionResult state finish dest (numerator/divisor) := by
  exact run_workDivWithQuotient state dest num den numerator divisor
    numeratorBits divisorBits numeratorBits pc destination numPointer denPointer
    numStored denStored oneStored hd hn hv numApart denApart numBound denBound
    ((Nat.div_le_self _ _).trans numBound) numRoom denRoom positive sp

end HermiteSVP.RiscvCandidate.MainExecution
