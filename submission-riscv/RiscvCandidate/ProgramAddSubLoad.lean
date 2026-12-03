import RiscvCandidate.ProgramAddSubStore
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def loadDestination (left : Bool) : Reg := if left then .x6 else .x7
def loadBase (left : Bool) : Reg := if left then .x17 else .x18
def loadLimit (left : Bool) : Reg := if left then .x20 else .x21

def loadPresent (left : Bool) (state : State) : Bool :=
  BitVec.ult (state.getReg .x22) (state.getReg (loadLimit left))

def loadInstructions (left : Bool) : List Instr :=
  [.BGEU .x22 (loadLimit left) 12,
   .ADD (loadDestination left) (loadBase left) .x5,
   .LD (loadDestination left) (loadDestination left) 16]

def loadBranchState (left : Bool) (state : State) : State :=
  execInstrBr state (.BGEU .x22 (loadLimit left) 12)

def loadAddressState (left : Bool) (state : State) : State :=
  execInstrBr (loadBranchState left state)
    (.ADD (loadDestination left) (loadBase left) .x5)

def loadReadState (left : Bool) (state : State) : State :=
  execInstrBr (loadAddressState left state)
    (.LD (loadDestination left) (loadDestination left) 16)

def loadEnd (left : Bool) (state : State) : State :=
  if loadPresent left state then loadReadState left state else loadBranchState left state

def loadSteps (left : Bool) (state : State) : Nat :=
  if loadPresent left state then 3 else 1

theorem bgeu_register (state : State) (left right reg : Reg) (offset : BitVec 13) :
    (execInstrBr state (.BGEU left right offset)).getReg reg = state.getReg reg := by
  cases branch : BitVec.ult (state.getReg left) (state.getReg right) <;>
    simp [execInstrBr, branch]

theorem bgeu_memory (state : State) (left right : Reg) (offset : BitVec 13)
    (address : BitVec 64) :
    (execInstrBr state (.BGEU left right offset)).getMem address = state.getMem address := by
  cases branch : BitVec.ult (state.getReg left) (state.getReg right) <;>
    simp [execInstrBr, branch]

theorem loadBranch_registers (left : Bool) (state : State) (reg : Reg) :
    (loadBranchState left state).getReg reg = state.getReg reg :=
  bgeu_register _ _ _ _ _

theorem loadBranch_memory (left : Bool) (state : State) (address : BitVec 64) :
    (loadBranchState left state).getMem address = state.getMem address :=
  bgeu_memory _ _ _ _ _

theorem loadBranch_pc (left : Bool) (state : State) :
    (loadBranchState left state).pc =
      if loadPresent left state then state.pc + 4 else state.pc + 12 := by
  unfold loadBranchState loadPresent
  cases branch : BitVec.ult (state.getReg .x22) (state.getReg (loadLimit left)) <;>
    simp [execInstrBr, branch, MachineState.setPC, signExtend13]

theorem loadRead_pc (left : Bool) (state : State) :
    (loadReadState left state).pc = (loadBranchState left state).pc + 8 := by
  simp [loadReadState, loadAddressState, execInstrBr, MachineState.setPC,
    BitVec.add_assoc]

theorem loadRead_value (left : Bool) (state : State) :
    (loadReadState left state).getReg (loadDestination left) =
      state.getMem (state.getReg (loadBase left) + state.getReg .x5 + 16) := by
  cases left <;>
    simp [loadReadState, loadAddressState, loadDestination, loadBase, execInstrBr,
      MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
      loadBranch_registers, loadBranch_memory, signExtend12]

theorem loadEnd_value (left : Bool) (state : State) :
    (loadEnd left state).getReg (loadDestination left) =
      if loadPresent left state then
        state.getMem (state.getReg (loadBase left) + state.getReg .x5 + 16)
      else state.getReg (loadDestination left) := by
  unfold loadEnd
  split <;> simp_all [loadRead_value, loadBranch_registers]

theorem loadEnd_pc (left : Bool) (state : State) :
    (loadEnd left state).pc = state.pc + 12 := by
  unfold loadEnd
  split <;> simp_all [loadRead_pc, loadBranch_pc, BitVec.add_assoc]

theorem loadEnd_memory (left : Bool) (state : State) (address : BitVec 64) :
    (loadEnd left state).getMem address = state.getMem address := by
  unfold loadEnd
  split <;> simp_all [loadReadState, loadAddressState, execInstrBr, loadBranch_memory]

theorem loadEnd_preserves_register (left : Bool) (state : State) (reg : Reg)
    (different : reg ≠ loadDestination left) :
    (loadEnd left state).getReg reg = state.getReg reg := by
  unfold loadEnd
  split
  · simp [loadReadState, loadAddressState, execInstrBr,
      MachineState.getReg_setReg_ne, Ne.symm different, loadBranch_registers]
  · exact loadBranch_registers left state reg

theorem optionalLoad_code (left : Bool) (index : Nat)
    (position : (left = true ∧ index = 659) ∨
      (left = false ∧ (index = 631 ∨ index = 662))) (i : Fin 3) :
    (fastCode (index + i.val)).bind decodeInstruction =
      some (.base ((loadInstructions left)[i.val]'(by simp [loadInstructions]))) := by
  rcases position with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> fin_cases i <;> rfl

theorem run_optionalLoad (left : Bool) (state : State) (index : Nat)
    (position : (left = true ∧ index = 659) ∨
      (left = false ∧ (index = 631 ∨ index = 662)))
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (source : loadPresent left state = true →
      accessValid (state.getReg (loadBase left) + state.getReg .x5 + 16) 8 = true) :
    Runs Program.image state (loadEnd left state) (loadSteps left state) (loadSteps left state) := by
  have indexBound : index ≤ 662 := by
    rcases position with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> omega
  have firstFetch := fetch_fast Program.image state index
    (.base (.BGEU .x22 (loadLimit left) 12)) (by omega) pc
    (optionalLoad_code left index position ⟨0, by decide⟩)
  have first : Runs Program.image state (loadBranchState left state) 1 1 :=
    Runs.ordinary firstFetch (by rfl)
  cases present : loadPresent left state with
  | false => simpa only [loadSteps, loadEnd, present, Bool.false_eq_true, if_false] using first
  | true =>
    have branchPC : (loadBranchState left state).pc =
        BitVec.ofNat 64 (4096 + 4 * (index + 1)) := by
      rw [loadBranch_pc, present, if_pos rfl, pc]
      change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1 <;> omega
    have addFetch := fetch_fast Program.image (loadBranchState left state) (index + 1)
      (.base (.ADD (loadDestination left) (loadBase left) .x5)) (by omega) branchPC
      (optionalLoad_code left index position ⟨1, by decide⟩)
    have addRun : Runs Program.image (loadBranchState left state) (loadAddressState left state) 1 1 :=
      Runs.ordinary addFetch (by rfl)
    have addressPC : (loadAddressState left state).pc =
        BitVec.ofNat 64 (4096 + 4 * (index + 2)) := by
      simp only [loadAddressState, execInstrBr, MachineState.setPC, branchPC]
      change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1 <;> omega
    have loadFetch := fetch_fast Program.image (loadAddressState left state) (index + 2)
      (.base (.LD (loadDestination left) (loadDestination left) 16)) (by omega) addressPC
      (optionalLoad_code left index position ⟨2, by decide⟩)
    have addressValue : (loadAddressState left state).getReg (loadDestination left) =
        state.getReg (loadBase left) + state.getReg .x5 := by
      cases left <;>
        simp [loadAddressState, loadDestination, loadBase, execInstrBr,
          MachineState.getReg_setReg_eq, loadBranch_registers]
    have guarded : memoryArgumentsValid (loadAddressState left state)
        (.LD (loadDestination left) (loadDestination left) 16) = true := by
      simp only [memoryArgumentsValid, memAccess, addressValue]
      simpa [signExtend12] using source present
    have loadRun : Runs Program.image (loadAddressState left state) (loadReadState left state) 1 1 := by
      apply Runs.ordinary loadFetch
      change (if memoryArgumentsValid (loadAddressState left state)
          (.LD (loadDestination left) (loadDestination left) 16) then
        some (loadReadState left state) else none) = some (loadReadState left state)
      rw [guarded]
      rfl
    have full := (first.thenDo addRun).thenDo loadRun
    simpa only [loadSteps, loadEnd, present, if_true] using full

attribute [irreducible] loadBranchState loadAddressState loadReadState loadEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
