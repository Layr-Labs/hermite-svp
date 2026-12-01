import RiscvCandidate.MainReduceRowLoop
import RiscvCandidate.MainReduceNative

/-! Memory and register frames for a complete reduction column. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def ColumnOutside (k j index : Nat) : Prop :=
  (index < 256 ∨ 282 ≤ index) ∧
  (∀ col, col < 8 → index ≠ reduceRowWork false k col) ∧
  (∀ col, col ≤ j → index ≠ reduceRowWork true k col)

def ColumnMemory (start finish : State) (k j : Nat) : Prop :=
  ∀ index, index < 288 → ColumnOutside k j index →
    SlotMemoryEq start finish (workSlot index)

def ColumnRegisters (start finish : State) : Prop :=
  ∀ reg, MainRegister reg → reg ≠ .x21 → reg ≠ .x24 →
    finish.getReg reg = start.getReg reg

theorem ColumnMemory.refl (state : State) (k j : Nat) : ColumnMemory state state k j :=
  fun _ _ _ => SlotMemoryEq.refl _ _
theorem ColumnMemory.trans {a b c : State} {k j : Nat}
    (ab : ColumnMemory a b k j) (bc : ColumnMemory b c k j) :
    ColumnMemory a c k j :=
  fun index hi ho => (ab index hi ho).trans (bc index hi ho)
theorem ColumnMemory.of_memory {a b : State} (k j : Nat)
    (memory : ∀ address, b.getMem address = a.getMem address) : ColumnMemory a b k j :=
  fun _ _ _ _ _ => memory _
theorem ColumnMemory.frame {a b : State} {k j index : Nat} {value : Int}
    (memory : ColumnMemory a b k j) (inside : index < 288)
    (outside : ColumnOutside k j index) (stored : StoresInt a (workSlot index) value) :
    StoresInt b (workSlot index) value := stored.frame (memory index inside outside)
theorem ColumnRegisters.refl (state : State) : ColumnRegisters state state :=
  fun _ _ _ _ => rfl
theorem ColumnRegisters.trans {a b c : State}
    (ab : ColumnRegisters a b) (bc : ColumnRegisters b c) : ColumnRegisters a c :=
  fun reg main n21 n24 => (bc reg main n21 n24).trans (ab reg main n21 n24)
theorem MainPreserved.column {a b : State} (main : MainPreserved a b) : ColumnRegisters a b :=
  fun reg h _ _ => main reg h
theorem RowRegisters.column {a b : State} (regs : RowRegisters a b) : ColumnRegisters a b :=
  fun reg h n21 _ => regs reg h n21

theorem WorkEffect.columnMemory {a b : State} {written : List Nat}
    (effect : WorkEffect a b written) (k j : Nat)
    (writes : ∀ index, index ∈ written → 256 ≤ index ∧ index < 282) :
    ColumnMemory a b k j := by
  intro index inside outside
  apply effect.memory index inside
  intro member
  have range := writes index member
  rcases outside.1 with low | high <;> omega

theorem RowMemory.columnMemory {a b : State} {coefficients : Bool} {k j limit : Nat}
    (memory : RowMemory a b coefficients k limit) (limitBound : limit ≤ 8)
    (coefficientBound : coefficients = true → limit ≤ j) : ColumnMemory a b k j := by
  intro index inside outside
  apply memory index inside (by rcases outside.1 with h|h <;> omega)
    (by rcases outside.1 with h|h <;> omega)
  intro col hc
  cases coefficients with
  | false => exact outside.2.1 col (by omega)
  | true => exact outside.2.2 col (by have := coefficientBound rfl; omega)

theorem WorkEffect.pivotMemory {a b : State} {k j : Nat}
    (effect : WorkEffect a b [259,260,reduceRowWork true k j]) : ColumnMemory a b k j := by
  intro index inside outside
  apply effect.memory index inside
  have last := outside.2.2 j (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  rcases outside.1 with h|h <;> exact ⟨by omega,by omega,last⟩

theorem columnOutside_constant (k j index : Nat) (hk : k < 8) (hj : j < 8)
    (large : 282 ≤ index) : ColumnOutside k j index := by
  refine ⟨Or.inr large,?_,?_⟩
  · intro col hc; have := reduceRowWork_lt false k col hk hc; omega
  · intro col hc; have := reduceRowWork_lt true k col hk (by omega); omega

theorem columnOutside_basis (k j row col : Nat) (hr : row < 8) (hc : col < 8) (other : row ≠ k) :
    ColumnOutside k j (8*row+col) := by
  refine ⟨Or.inl ?_,?_,?_⟩
  · omega
  · intro c h
    simpa only [reduceRowWork,Bool.false_eq_true,ite_false,Nat.zero_add] using
      reduceRowWork_ne false row col k c hc h (Or.inl other)
  · intro c h
    simp only [reduceRowWork,ite_true]
    omega

end HermiteSVP.RiscvCandidate.MainExecution
