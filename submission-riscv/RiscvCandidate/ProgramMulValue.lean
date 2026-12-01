import RiscvCandidate.ProgramMulLoop
import RiscvCandidate.LimbMemory

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout

theorem rowEnd_value_memory (rightCount : Nat) (state : State)
    (pointer : BitVec 64) (count : Nat) :
    limbMemoryValue (rowEnd rightCount state) pointer count =
      limbMemoryValue (limbRowEnd rightCount (setupEnd state)) pointer count :=
  limbMemoryValue_congr _ _ _ _ (fun _ _ => rowEnd_memory rightCount state _)

theorem setupEnd_value_memory (state : State) (pointer : BitVec 64) (count : Nat) :
    limbMemoryValue (setupEnd state) pointer count = limbMemoryValue state pointer count :=
  limbMemoryValue_congr _ _ _ _ (fun _ _ => setupEnd_memory state _)

theorem rowEnd_memory_frame (rightCount row : Nat) (state : State) (address : BitVec 64)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (outside : ∀ i ≤ rightCount,
      address ≠ wordAddress (state.getReg .x16) (16 + 8 * (row + i))) :
    (rowEnd rightCount state).getMem address = state.getMem address := by
  rw [rowEnd_memory, limbRowEnd_memory_frame, setupEnd_memory]
  intro i hi
  rw [(setupEnd_registers state row counter).2.2.2.1, rowAddress_add]
  exact outside i hi

/-- The concrete outer-row step writes its scalar product into the correct
destination slice and carries one extra digit. -/
theorem rowEnd_slice (rightCount row : Nat) (state : State)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16))
    (disjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (fit : row + rightCount < Program.limbCapacity)
    (scalar : (state.getMem (wordAddress (state.getReg .x17) (16 + 8 * row))).toNat < limbBase)
    (source : ∀ i < rightCount,
      (state.getMem (wordAddress (state.getReg .x18) (16 + 8 * i))).toNat < limbBase)
    (destination : ∀ i < rightCount,
      (state.getMem (wordAddress (state.getReg .x16) (16 + 8 * (row + i)))).toNat < limbBase) :
    limbMemoryValue (rowEnd rightCount state)
        (wordAddress (state.getReg .x16) (16 + 8 * row)) (rightCount + 1) =
      (state.getMem (wordAddress (state.getReg .x17) (16 + 8 * row))).toNat *
          limbMemoryValue state (wordAddress (state.getReg .x18) 16) rightCount +
        limbMemoryValue state (wordAddress (state.getReg .x16) (16 + 8 * row)) rightCount ∧
    ∀ i ≤ rightCount,
      ((rowEnd rightCount state).getMem
        (wordAddress (state.getReg .x16) (16 + 8 * (row + i)))).toNat < limbBase := by
  have registers := setupEnd_registers state row counter
  obtain ⟨_, _, separate, distinct⟩ :=
    row_buffers (state.getReg .x18) (state.getReg .x16) row rightCount
      rightSafe destinationSafe disjoint fit
  have arithmetic := limbRowEnd_correct rightCount (setupEnd state)
    (by rw [registers.1]; exact scalar)
    (by rw [registers.2.1]; decide)
    (by intro i hi
        rw [registers.2.2.1, wordAddress_add, setupEnd_memory]
        exact source i hi)
    (by intro i hi
        rw [registers.2.2.2.1, rowAddress_add, setupEnd_memory]
        exact destination i hi)
    (by simpa only [registers.2.2.1, registers.2.2.2.1] using separate)
    (by simpa only [registers.2.2.2.1] using distinct)
  have carryNat : ((setupEnd state).getReg .x9).toNat = 0 := by
    rw [registers.2.1]
    rfl
  refine ⟨?_, ?_⟩
  · rw [rowEnd_value_memory]
    simpa only [registers.1, registers.2.2.1, registers.2.2.2.1,
      carryNat, Nat.add_zero, setupEnd_value_memory] using arithmetic.1
  · intro i hi
    rw [rowEnd_memory]
    have result := arithmetic.2 i hi
    rw [registers.2.2.2.1, rowAddress_add] at result
    exact result

theorem rowEnd_prefix (rightCount row : Nat) (state : State)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (destinationSafe : SlotSafe (state.getReg .x16))
    (fit : row + rightCount < Program.limbCapacity) :
    limbMemoryValue (rowEnd rightCount state) (wordAddress (state.getReg .x16) 16) row =
      limbMemoryValue state (wordAddress (state.getReg .x16) 16) row := by
  apply limbMemoryValue_congr
  intro i hi
  rw [wordAddress_add]
  apply rowEnd_memory_frame rightCount row state _ counter
  intro j hj
  exact slotLimb_distinct destinationSafe i (row + j)
    (by omega) (by omega) (by omega)

theorem rowEnd_suffix (rightCount row tailCount : Nat) (state : State)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (destinationSafe : SlotSafe (state.getReg .x16))
    (fit : row + (rightCount + 1) + tailCount ≤ Program.limbCapacity) :
    limbMemoryValue (rowEnd rightCount state)
        (wordAddress (state.getReg .x16) (16 + 8 * (row + (rightCount + 1)))) tailCount =
      limbMemoryValue state
        (wordAddress (state.getReg .x16) (16 + 8 * (row + (rightCount + 1)))) tailCount := by
  apply limbMemoryValue_congr
  intro i hi
  rw [rowAddress_add]
  apply rowEnd_memory_frame rightCount row state _ counter
  intro j hj
  exact slotLimb_distinct destinationSafe (row + (rightCount + 1) + i) (row + j)
    (by omega) (by omega) (by omega)

/-- A schoolbook row adds its scalar product at place value `2^(32*row)`.
The fresh carry cell starts at zero; all later cells and earlier digits are
preserved by the machine memory frame. -/
theorem rowEnd_value (rightCount row tailCount : Nat) (state : State)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16))
    (disjoint : SlotsDisjoint (state.getReg .x18) (state.getReg .x16))
    (fit : row + (rightCount + 1) + tailCount ≤ Program.limbCapacity)
    (scalar : (state.getMem (wordAddress (state.getReg .x17) (16 + 8 * row))).toNat < limbBase)
    (source : ∀ i < rightCount,
      (state.getMem (wordAddress (state.getReg .x18) (16 + 8 * i))).toNat < limbBase)
    (destination : ∀ i < rightCount,
      (state.getMem (wordAddress (state.getReg .x16) (16 + 8 * (row + i)))).toNat < limbBase)
    (freshCarry : state.getMem
      (wordAddress (state.getReg .x16) (16 + 8 * (row + rightCount))) = 0) :
    limbMemoryValue (rowEnd rightCount state) (wordAddress (state.getReg .x16) 16)
        (row + (rightCount + 1) + tailCount) =
      limbMemoryValue state (wordAddress (state.getReg .x16) 16)
          (row + (rightCount + 1) + tailCount) +
        limbBase ^ row *
          ((state.getMem (wordAddress (state.getReg .x17) (16 + 8 * row))).toNat *
            limbMemoryValue state (wordAddress (state.getReg .x18) 16) rightCount) := by
  have rowFit : row + rightCount < Program.limbCapacity := by omega
  have arithmetic := (rowEnd_slice rightCount row state counter rightSafe destinationSafe
    disjoint rowFit scalar source destination).1
  have oldSlice :
      limbMemoryValue state (wordAddress (state.getReg .x16) (16 + 8 * row))
          (rightCount + 1) =
        limbMemoryValue state (wordAddress (state.getReg .x16) (16 + 8 * row)) rightCount := by
    rw [limbMemoryValue_append state _ rightCount 1, rowAddress_add]
    simp [limbMemoryValue, freshCarry]
  apply limbMemoryValue_slice
  · exact rowEnd_prefix rightCount row state counter destinationSafe rowFit
  · simpa only [wordAddress_add] using
      rowEnd_suffix rightCount row tailCount state counter destinationSafe fit
  · simp only [wordAddress_add]
    rw [arithmetic, oldSlice]
    omega

end HermiteSVP.RiscvCandidate.ProgramMul
