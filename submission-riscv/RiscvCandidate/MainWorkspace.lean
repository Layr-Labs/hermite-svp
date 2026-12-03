import RiscvCandidate.MainPrimitives

/-! Address and frame facts for the fixed main-program workspace. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramFrame144
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def workSlot (index : Nat) : BitVec 64 := indexedSlot Program.basisBase index
def MainRegister (reg : Reg) : Prop :=
  reg = .x2 ∨ reg = .x16 ∨ reg = .x17 ∨ reg = .x18 ∨ reg = .x19 ∨ reg = .x20 ∨
  reg = .x21 ∨ reg = .x22 ∨ reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨
  reg = .x27 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 ∨ reg = .x31
/-- Main registers that survive a size-reduction sweep, which uses `x16`, `x17`, `x22` as
row-loop scratch. -/
@[simp] def SweepKept (reg : Reg) : Prop :=
  MainRegister reg ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x22
def MainPreserved (start finish : State) : Prop :=
  ∀ reg, MainRegister reg → finish.getReg reg = start.getReg reg

theorem MainPreserved.refl (state : State) : MainPreserved state state := by
  intro reg _; rfl
theorem MainPreserved.trans {a b c : State}
    (ab : MainPreserved a b) (bc : MainPreserved b c) : MainPreserved a c := by
  intro reg saved; exact (bc reg saved).trans (ab reg saved)
theorem IntegerCallResult.main {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) : MainPreserved start finish := by
  intro reg saved
  exact result.register reg (Or.inr saved)

theorem workSlot_safe (index : Nat) (inside : index < 288) : SlotSafe (workSlot index) := by
  apply indexedSlot_safe _ _ (by decide)
  unfold Program.basisBase
  omega
theorem workSlot_toNat (index : Nat) (inside : index < 288) :
    (workSlot index).toNat = 1048576 + 4096 * index := by
  apply indexedSlot_toNat
  unfold Program.basisBase
  omega
theorem workSlot_disjoint (first second : Nat) (hf : first < 288) (hs : second < 288)
    (different : first ≠ second) : SlotsDisjoint (workSlot first) (workSlot second) := by
  apply indexedSlot_disjoint
  · unfold Program.basisBase; omega
  · unfold Program.basisBase; omega
  · exact different

theorem basisSlot_work (row col : Nat) : basisSlot row col = workSlot (8 * row + col) := rfl
theorem coefficientSlot_work (row col : Nat) :
    coefficientSlot row col = workSlot (64 + 8 * row + col) := by
  unfold coefficientSlot matrixSlot workSlot indexedSlot Program.coefficientsBase Program.basisBase
  congr 1
  omega
theorem gramSlot_work (row col : Nat) :
    gramSlot row col = workSlot (128 + 8 * row + col) := by
  unfold gramSlot matrixSlot workSlot indexedSlot Program.gramBase Program.basisBase
  congr 1
  omega
theorem determinantSlot_work (index : Nat) : determinantSlot index = workSlot (192 + index) := by
  unfold determinantSlot workSlot indexedSlot Program.determinantsBase Program.basisBase
  congr 1
  omega
theorem temporarySlot_work (index : Nat) : temporarySlot index = workSlot (256 + index) := by
  unfold temporarySlot workSlot indexedSlot Program.temporaryBase Program.basisBase
  congr 1
  omega

theorem mainStack_safe (state : State)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    RegionSafe (frameBase state) 144 := by
  unfold frameBase
  rw [sp]
  unfold RegionSafe
  decide
theorem workSlot_stack (state : State) (index : Nat) (inside : index < 288)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    RegionsDisjoint (workSlot index) 4096 (frameBase state) 144 := by
  unfold RegionsDisjoint
  rw [workSlot_toNat index inside]
  left
  unfold frameBase
  rw [sp]
  change 1048576 + 4096 * index + 4096 ≤ 50331504
  omega

theorem IntegerCallResult.workFrame {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) (destination index : Nat)
    (dest : start.getReg .x10 = workSlot destination) (hd : destination < 288)
    (hi : index < 288) (different : index ≠ destination)
    (sp : start.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    SlotMemoryEq start finish (workSlot index) := by
  apply result.frame (workSlot index) (workSlot_safe index hi)
  · rw [dest]; exact workSlot_safe destination hd
  · rw [dest]; exact workSlot_disjoint index destination hi hd different
  · exact mainStack_safe start sp
  · exact workSlot_stack start index hi sp

theorem SlotMemoryEq.refl (state : State) (address : BitVec 64) :
    SlotMemoryEq state state address := by intro offset _; rfl
theorem SlotMemoryEq.trans {a b c : State} {address : BitVec 64}
    (ab : SlotMemoryEq a b address) (bc : SlotMemoryEq b c address) :
    SlotMemoryEq a c address := by intro offset inside; exact (bc offset inside).trans (ab offset inside)

end HermiteSVP.RiscvCandidate.MainExecution
