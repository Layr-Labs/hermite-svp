import RiscvCandidate.MainWorkspace

/-! Concrete arithmetic calls specialized to the main program's fixed slots.
These wrappers discharge address/stack obligations uniformly. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramFrame144
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure WorkEffect (start finish : State) (written : List Nat) : Prop where
  main : MainPreserved start finish
  memory : ∀ index, index < 288 → index ∉ written → SlotMemoryEq start finish (workSlot index)

theorem WorkEffect.refl (state : State) : WorkEffect state state [] :=
  ⟨MainPreserved.refl state, fun _ _ _ => SlotMemoryEq.refl _ _⟩
theorem WorkEffect.trans {a b c : State} {first second : List Nat}
    (ab : WorkEffect a b first) (bc : WorkEffect b c second) :
    WorkEffect a c (first ++ second) := by
  refine ⟨ab.main.trans bc.main, ?_⟩
  intro index bound outside
  have sides : index ∉ first ∧ index ∉ second := by simpa using outside
  exact (ab.memory index bound sides.1).trans (bc.memory index bound sides.2)
theorem WorkEffect.frame {a b : State} {written : List Nat} {value : Int}
    (effect : WorkEffect a b written) (index : Nat) (inside : index < 288)
    (outside : index ∉ written) (stored : StoresInt a (workSlot index) value) :
    StoresInt b (workSlot index) value :=
  stored.frame (effect.memory index inside outside)
theorem WorkEffect.of_memory {a b : State} (main : MainPreserved a b)
    (memory : ∀ address, b.getMem address = a.getMem address) : WorkEffect a b [] := by
  exact ⟨main, fun _ _ _ offset _ => memory _⟩
theorem IntegerCallResult.effect {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) (destination : Nat)
    (dest : start.getReg .x10 = workSlot destination) (hd : destination < 288)
    (sp : start.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    WorkEffect start finish [destination] := by
  refine ⟨result.main, ?_⟩
  intro index inside outside
  exact result.workFrame destination index dest hd inside (by simpa using outside) sp

structure WorkCallResult (start finish : State) (destination : Nat) (value : Int) : Prop where
  stored : StoresInt finish (workSlot destination) value
  pc : finish.pc = start.getReg .x1 &&& ~~~(1#64)
  effect : WorkEffect start finish [destination]

theorem run_workCopy (state : State) (dest source : Nat) (value : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 520))
    (destination : state.getReg .x10 = workSlot dest)
    (src : state.getReg .x11 = workSlot source)
    (stored : StoresInt state (workSlot source) value)
    (hd : dest < 288) (hs : source < 288) (different : source ≠ dest)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 1544 ∧
      WorkCallResult state finish dest value := by
  obtain ⟨finish,steps,run,cost,result⟩ := run_copy_int state value pc
    (by rwa [src]) (by rw [src]; exact workSlot_safe source hs)
    (by rw [destination]; exact workSlot_safe dest hd)
    (by rw [src,destination]; exact workSlot_disjoint source dest hs hd different)
  exact ⟨finish,steps,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect dest destination hd sp⟩⟩

theorem run_workCopyBounded (state : State) (dest source : Nat) (value : Int) (valueBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 520))
    (destination : state.getReg .x10 = workSlot dest)
    (src : state.getReg .x11 = workSlot source)
    (stored : StoresInt state (workSlot source) value)
    (hd : dest < 288) (hs : source < 288) (different : source ≠ dest)
    (valueBound : value.natAbs ≤ 2^valueBits)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ copyCallBudget valueBits ∧
      WorkCallResult state finish dest value := by
  obtain ⟨finish,steps,run,cost,result⟩ := run_copy_int_bounded state value valueBits pc
    (by rwa [src]) (by rw [src]; exact workSlot_safe source hs)
    (by rw [destination]; exact workSlot_safe dest hd)
    valueBound (by rw [src,destination]; exact workSlot_disjoint source dest hs hd different)
  exact ⟨finish,steps,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect dest destination hd sp⟩⟩

theorem run_workAddSubBounded (state : State) (dest leftIndex rightIndex : Nat)
    (left right : Int) (subtract : Bool) (operandBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * ProgramAddSub.entryIndex subtract))
    (destination : state.getReg .x10 = workSlot dest)
    (lhs : state.getReg .x11 = workSlot leftIndex)
    (rhs : state.getReg .x12 = workSlot rightIndex)
    (leftStored : StoresInt state (workSlot leftIndex) left)
    (rightStored : StoresInt state (workSlot rightIndex) right)
    (hd : dest < 288) (hl : leftIndex < 288) (hr : rightIndex < 288)
    (leftApart : leftIndex ≠ dest) (rightApart : rightIndex ≠ dest)
    (leftBound : left.natAbs ≤ 2^operandBits) (rightBound : right.natAbs ≤ 2^operandBits)
    (capacity : operandBits/32+1 < 256)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ addSubCallBudget operandBits ∧
      WorkCallResult state finish dest (if subtract then left-right else left+right) := by
  obtain ⟨finish,steps,run,cost,result⟩ := run_addsub_int state left right subtract operandBits pc
    (by rwa [lhs]) (by rwa [rhs])
    (by rw [lhs]; exact workSlot_safe _ hl)
    (by rw [rhs]; exact workSlot_safe _ hr)
    (by rw [destination]; exact workSlot_safe _ hd)
    (by rw [lhs,destination]; exact workSlot_disjoint _ _ hl hd leftApart)
    (by rw [rhs,destination]; exact workSlot_disjoint _ _ hr hd rightApart)
    leftBound rightBound capacity (mainStack_safe state sp)
    (by rw [lhs]; exact workSlot_stack state _ hl sp)
    (by rw [rhs]; exact workSlot_stack state _ hr sp)
    (by rw [destination]; exact workSlot_stack state _ hd sp)
  exact ⟨finish,steps,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect dest destination hd sp⟩⟩

theorem run_workAddSubDirect (state : State) (dest leftIndex rightIndex : Nat)
    (left right : Int) (subtract : Bool) (operandBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1712))
    (flag : state.getReg .x13 = ProgramAddSubFrame.signWord subtract)
    (destination : state.getReg .x10 = workSlot dest)
    (lhs : state.getReg .x11 = workSlot leftIndex)
    (rhs : state.getReg .x12 = workSlot rightIndex)
    (leftStored : StoresInt state (workSlot leftIndex) left)
    (rightStored : StoresInt state (workSlot rightIndex) right)
    (hd : dest < 288) (hl : leftIndex < 288) (hr : rightIndex < 288)
    (leftApart : leftIndex ≠ dest) (rightApart : rightIndex ≠ dest)
    (leftBound : left.natAbs ≤ 2^operandBits) (rightBound : right.natAbs ≤ 2^operandBits)
    (capacity : operandBits/32+1 < 256)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps + 2 ≤ addSubCallBudget operandBits ∧
      WorkCallResult state finish dest (if subtract then left-right else left+right) := by
  obtain ⟨finish,steps,run,cost,result⟩ := run_addsub_intDirect state left right subtract operandBits pc flag
    (by rwa [lhs]) (by rwa [rhs])
    (by rw [lhs]; exact workSlot_safe _ hl)
    (by rw [rhs]; exact workSlot_safe _ hr)
    (by rw [destination]; exact workSlot_safe _ hd)
    (by rw [lhs,destination]; exact workSlot_disjoint _ _ hl hd leftApart)
    (by rw [rhs,destination]; exact workSlot_disjoint _ _ hr hd rightApart)
    leftBound rightBound capacity (mainStack_safe state sp)
    (by rw [lhs]; exact workSlot_stack state _ hl sp)
    (by rw [rhs]; exact workSlot_stack state _ hr sp)
    (by rw [destination]; exact workSlot_stack state _ hd sp)
  exact ⟨finish,steps,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect dest destination hd sp⟩⟩

theorem run_workAddSub (state : State) (dest leftIndex rightIndex : Nat)
    (left right : Int) (subtract : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * ProgramAddSub.entryIndex subtract))
    (destination : state.getReg .x10 = workSlot dest)
    (lhs : state.getReg .x11 = workSlot leftIndex)
    (rhs : state.getReg .x12 = workSlot rightIndex)
    (leftStored : StoresInt state (workSlot leftIndex) left)
    (rightStored : StoresInt state (workSlot rightIndex) right)
    (hd : dest < 288) (hl : leftIndex < 288) (hr : rightIndex < 288)
    (leftApart : leftIndex ≠ dest) (rightApart : rightIndex ≠ dest)
    (leftBound : left.natAbs ≤ 2^5506) (rightBound : right.natAbs ≤ 2^5506)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 2814 ∧
      WorkCallResult state finish dest (if subtract then left-right else left+right) := by
  exact run_workAddSubBounded state dest leftIndex rightIndex left right subtract 5506
    pc destination lhs rhs leftStored rightStored hd hl hr leftApart rightApart
    leftBound rightBound (by decide) sp

theorem run_workMul (state : State) (dest leftIndex rightIndex : Nat)
    (left right : Int) (leftBits rightBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 707))
    (destination : state.getReg .x10 = workSlot dest)
    (lhs : state.getReg .x11 = workSlot leftIndex)
    (rhs : state.getReg .x12 = workSlot rightIndex)
    (leftStored : StoresInt state (workSlot leftIndex) left)
    (rightStored : StoresInt state (workSlot rightIndex) right)
    (hd : dest < 288) (hl : leftIndex < 288) (hr : rightIndex < 288)
    (leftApart : leftIndex ≠ dest) (rightApart : rightIndex ≠ dest)
    (leftBound : left.natAbs ≤ 2^leftBits) (rightBound : right.natAbs ≤ 2^rightBits)
    (capacity : leftBits/32+1 + (rightBits/32+1) ≤ 256)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ ProgramMul.multiplicationCallBudget (leftBits/32+1) (rightBits/32+1) ∧
      WorkCallResult state finish dest (left*right) := by
  obtain ⟨finish,steps,cycles,run,cost,result⟩ := run_mul_int state left right leftBits rightBits pc
    (by rwa [lhs]) (by rwa [rhs])
    (by rw [lhs]; exact workSlot_safe _ hl)
    (by rw [rhs]; exact workSlot_safe _ hr)
    (by rw [destination]; exact workSlot_safe _ hd)
    (by rw [lhs,destination]; exact workSlot_disjoint _ _ hl hd leftApart)
    (by rw [rhs,destination]; exact workSlot_disjoint _ _ hr hd rightApart)
    leftBound rightBound capacity (mainStack_safe state sp)
    (by rw [lhs]; exact workSlot_stack state _ hl sp)
    (by rw [rhs]; exact workSlot_stack state _ hr sp)
    (by rw [destination]; exact workSlot_stack state _ hd sp)
  exact ⟨finish,steps,cycles,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect dest destination hd sp⟩⟩

theorem run_workMulDirect (state : State) (dest leftIndex rightIndex : Nat)
    (left right : Int) (leftBits rightBits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2436))
    (destination : state.getReg .x10 = workSlot dest)
    (lhs : state.getReg .x11 = workSlot leftIndex)
    (rhs : state.getReg .x12 = workSlot rightIndex)
    (leftStored : StoresInt state (workSlot leftIndex) left)
    (rightStored : StoresInt state (workSlot rightIndex) right)
    (hd : dest < 288) (hl : leftIndex < 288) (hr : rightIndex < 288)
    (leftApart : leftIndex ≠ dest) (rightApart : rightIndex ≠ dest)
    (leftBound : left.natAbs ≤ 2^leftBits) (rightBound : right.natAbs ≤ 2^rightBits)
    (capacity : leftBits/32+1 + (rightBits/32+1) ≤ 256)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles + 1 ≤ ProgramMul.multiplicationCallBudget (leftBits/32+1) (rightBits/32+1) ∧
      WorkCallResult state finish dest (left*right) := by
  obtain ⟨finish,steps,cycles,run,cost,result⟩ := run_mul_intDirect state left right leftBits rightBits pc
    (by rwa [lhs]) (by rwa [rhs])
    (by rw [lhs]; exact workSlot_safe _ hl)
    (by rw [rhs]; exact workSlot_safe _ hr)
    (by rw [destination]; exact workSlot_safe _ hd)
    (by rw [lhs,destination]; exact workSlot_disjoint _ _ hl hd leftApart)
    (by rw [rhs,destination]; exact workSlot_disjoint _ _ hr hd rightApart)
    leftBound rightBound capacity (mainStack_safe state sp)
    (by rw [lhs]; exact workSlot_stack state _ hl sp)
    (by rw [rhs]; exact workSlot_stack state _ hr sp)
    (by rw [destination]; exact workSlot_stack state _ hd sp)
  exact ⟨finish,steps,cycles,run,cost,⟨by simpa only [destination] using result.stored,
    result.pc,result.effect dest destination hd sp⟩⟩

end HermiteSVP.RiscvCandidate.MainExecution
