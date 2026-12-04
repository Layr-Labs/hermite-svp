import RiscvCandidate.ProgramMulValue

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout

theorem rowsEnd_succ_last (rightCount count : Nat) (state : State) :
    rowsEnd rightCount (count + 1) state = rowEnd rightCount (rowsEnd rightCount count state) :=
  Function.iterate_succ_apply' (rowEnd rightCount) count state

/-- The outer schoolbook invariant includes the full memory frame: neither
operand, the saved stack frame, nor any unrelated slot can change. -/
structure RowsInvariant (initial : State) (leftCount rightCount completed : Nat)
    (current : State) : Prop where
  destination : current.getReg .x16 = initial.getReg .x16
  left : current.getReg .x17 = initial.getReg .x17
  right : current.getReg .x18 = initial.getReg .x18
  counter : current.getReg .x21 = BitVec.ofNat 64 completed
  frame : ∀ address,
    (∀ i < leftCount + rightCount,
      address ≠ wordAddress (initial.getReg .x16) (16 + 8 * i)) →
    current.getMem address = initial.getMem address
  value : limbMemoryValue current (wordAddress (initial.getReg .x16) 16)
      (leftCount + rightCount) =
    limbMemoryValue initial (wordAddress (initial.getReg .x17) 16) completed *
      limbMemoryValue initial (wordAddress (initial.getReg .x18) 16) rightCount
  digits : ∀ i < leftCount + rightCount,
    (current.getMem (wordAddress (initial.getReg .x16) (16 + 8 * i))).toNat < limbBase
  tail : ∀ i < leftCount + rightCount, completed + rightCount ≤ i →
    current.getMem (wordAddress (initial.getReg .x16) (16 + 8 * i)) = 0

theorem RowsInvariant.other_slot {initial : State} {leftCount rightCount completed : Nat}
    {current : State} (invariant : RowsInvariant initial leftCount rightCount completed current)
    (fit : leftCount + rightCount ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (initial.getReg .x16))
    (address : BitVec 64) (safe : SlotSafe address)
    (disjoint : SlotsDisjoint address (initial.getReg .x16))
    (offset : Nat) (inside : offset < Program.integerBytes) :
    current.getMem (wordAddress address offset) = initial.getMem (wordAddress address offset) := by
  apply invariant.frame
  intro i hi
  apply wordAddress_separate safe destinationSafe disjoint offset (16 + 8 * i) inside
  change 16 + 8 * i < 4096
  change leftCount + rightCount ≤ 256 at fit
  omega

theorem RowsInvariant.other_value {initial : State} {leftCount rightCount completed : Nat}
    {current : State} (invariant : RowsInvariant initial leftCount rightCount completed current)
    (fit : leftCount + rightCount ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (initial.getReg .x16))
    (address : BitVec 64) (safe : SlotSafe address)
    (disjoint : SlotsDisjoint address (initial.getReg .x16))
    (count : Nat) (bounded : count ≤ Program.limbCapacity) :
    limbMemoryValue current (wordAddress address 16) count =
      limbMemoryValue initial (wordAddress address 16) count := by
  apply limbMemoryValue_congr
  intro i hi
  rw [wordAddress_add]
  apply invariant.other_slot fit destinationSafe address safe disjoint
  change 16 + 8 * i < 4096
  change count ≤ 256 at bounded
  omega

theorem limbMemoryValue_succ_last (state : State) (pointer : BitVec 64) (count : Nat) :
    limbMemoryValue state pointer (count + 1) =
      limbMemoryValue state pointer count +
        limbBase ^ count * (state.getMem (pointer + BitVec.ofNat 64 (8 * count))).toNat := by
  rw [limbMemoryValue_append state pointer count 1]
  simp only [limbMemoryValue, Nat.mul_zero, Nat.add_zero]

theorem RowsInvariant.next {initial : State} {leftCount rightCount completed : Nat}
    {current : State} (invariant : RowsInvariant initial leftCount rightCount completed current)
    (fit : leftCount + rightCount ≤ Program.limbCapacity)
    (remaining : completed < leftCount)
    (leftSafe : SlotSafe (initial.getReg .x17))
    (rightSafe : SlotSafe (initial.getReg .x18))
    (destinationSafe : SlotSafe (initial.getReg .x16))
    (leftDisjoint : SlotsDisjoint (initial.getReg .x17) (initial.getReg .x16))
    (rightDisjoint : SlotsDisjoint (initial.getReg .x18) (initial.getReg .x16))
    (leftDigits : ∀ i < leftCount,
      (initial.getMem (wordAddress (initial.getReg .x17) (16 + 8 * i))).toNat < limbBase)
    (rightDigits : ∀ i < rightCount,
      (initial.getMem (wordAddress (initial.getReg .x18) (16 + 8 * i))).toNat < limbBase) :
    RowsInvariant initial leftCount rightCount (completed + 1) (rowEnd rightCount current) := by
  have capacity : leftCount + rightCount ≤ 256 := fit
  have scalarMemory := invariant.other_slot fit destinationSafe _ leftSafe leftDisjoint
    (16 + 8 * completed) (by change 16 + 8 * completed < 4096; omega)
  have scalar : (current.getMem
      (wordAddress (current.getReg .x17) (16 + 8 * completed))).toNat < limbBase := by
    rw [invariant.left, scalarMemory]
    exact leftDigits completed remaining
  have source (i : Nat) (hi : i < rightCount) :
      (current.getMem (wordAddress (current.getReg .x18) (16 + 8 * i))).toNat < limbBase := by
    rw [invariant.right, invariant.other_slot fit destinationSafe _ rightSafe rightDisjoint
      (16 + 8 * i) (by change 16 + 8 * i < 4096; omega)]
    exact rightDigits i hi
  have destination (i : Nat) (hi : i < rightCount) :
      (current.getMem (wordAddress (current.getReg .x16)
        (16 + 8 * (completed + i)))).toNat < limbBase := by
    rw [invariant.destination]
    exact invariant.digits (completed + i) (by omega)
  have rightSafeNow : SlotSafe (current.getReg .x18) := by rwa [invariant.right]
  have destinationSafeNow : SlotSafe (current.getReg .x16) := by rwa [invariant.destination]
  have disjointNow : SlotsDisjoint (current.getReg .x18) (current.getReg .x16) := by
    rwa [invariant.right, invariant.destination]
  have rowFit : completed + rightCount < Program.limbCapacity := by omega
  have slice := rowEnd_slice rightCount completed current invariant.counter
    rightSafeNow destinationSafeNow disjointNow rowFit scalar source destination
  refine ⟨(rowEnd_stable _ _ .x16 (by simp)).trans invariant.destination,
    (rowEnd_stable _ _ .x17 (by simp)).trans invariant.left,
    (rowEnd_stable _ _ .x18 (by simp)).trans invariant.right,
    rowEnd_counter rightCount current completed invariant.counter, ?_, ?_, ?_, ?_⟩
  · intro address outside
    rw [rowEnd_memory_frame rightCount completed current address invariant.counter]
    · exact invariant.frame address outside
    · intro i hi
      rw [invariant.destination]
      exact outside (completed + i) (by omega)
  · have length : completed + (rightCount + 1) + (leftCount - (completed + 1)) =
        leftCount + rightCount := by omega
    have update := rowEnd_value rightCount completed (leftCount - (completed + 1)) current
      invariant.counter rightSafeNow destinationSafeNow disjointNow
      (by rw [length]; exact fit) scalar source destination (by
        rw [invariant.destination]
        exact invariant.tail (completed + rightCount) (by omega) (le_refl _))
    rw [length, invariant.destination, invariant.left, invariant.right, scalarMemory,
      invariant.other_value fit destinationSafe _ rightSafe rightDisjoint rightCount (by omega),
      invariant.value] at update
    rw [update, limbMemoryValue_succ_last, wordAddress_add]
    ring
  · intro i hi
    by_cases inside : completed ≤ i ∧ i ≤ completed + rightCount
    · have result := slice.2 (i - completed) (by omega)
      have same : completed + (i - completed) = i := by omega
      simpa only [invariant.destination, same] using result
    · rw [rowEnd_memory_frame rightCount completed current _ invariant.counter]
      · exact invariant.digits i hi
      · intro j hj
        rw [invariant.destination]
        exact slotLimb_distinct destinationSafe i (completed + j)
          (by omega) (by omega) (by omega)
  · intro i hi afterWindow
    rw [rowEnd_memory_frame rightCount completed current _ invariant.counter]
    · exact invariant.tail i hi (by omega)
    · intro j hj
      rw [invariant.destination]
      exact slotLimb_distinct destinationSafe i (completed + j)
        (by omega) (by omega) (by omega)

/-- The actual image's nested schoolbook loops multiply the two unsigned
operand magnitudes. This covers every row and every carry, not a sampled
execution or a mathematical replacement for the machine. -/
theorem rowsEnd_correct (leftCount rightCount : Nat) (initial : State)
    (fit : leftCount + rightCount ≤ Program.limbCapacity)
    (counter : initial.getReg .x21 = 0)
    (leftSafe : SlotSafe (initial.getReg .x17))
    (rightSafe : SlotSafe (initial.getReg .x18))
    (destinationSafe : SlotSafe (initial.getReg .x16))
    (leftDisjoint : SlotsDisjoint (initial.getReg .x17) (initial.getReg .x16))
    (rightDisjoint : SlotsDisjoint (initial.getReg .x18) (initial.getReg .x16))
    (leftDigits : ∀ i < leftCount,
      (initial.getMem (wordAddress (initial.getReg .x17) (16 + 8 * i))).toNat < limbBase)
    (rightDigits : ∀ i < rightCount,
      (initial.getMem (wordAddress (initial.getReg .x18) (16 + 8 * i))).toNat < limbBase)
    (cleared : ∀ i < leftCount + rightCount,
      initial.getMem (wordAddress (initial.getReg .x16) (16 + 8 * i)) = 0) :
    RowsInvariant initial leftCount rightCount leftCount (rowsEnd rightCount leftCount initial) := by
  have start : RowsInvariant initial leftCount rightCount 0 initial := by
    refine ⟨rfl, rfl, rfl, counter.trans rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · rw [limbMemoryValue_zero initial _ _ (by
        intro i hi
        rw [wordAddress_add]
        exact cleared i hi)]
      simp only [limbMemoryValue, Nat.zero_mul]
    · intro i hi
      rw [cleared i hi]
      decide
    · intro i hi _
      exact cleared i hi
  have iterate (count : Nat) (bounded : count ≤ leftCount) :
      RowsInvariant initial leftCount rightCount count (rowsEnd rightCount count initial) := by
    induction count with
    | zero => simpa only [rowsEnd_zero] using start
    | succ count ih =>
      rw [rowsEnd_succ_last]
      exact (ih (by omega)).next fit (by omega) leftSafe rightSafe destinationSafe
        leftDisjoint rightDisjoint leftDigits rightDigits
  exact iterate leftCount (le_refl _)

end HermiteSVP.RiscvCandidate.ProgramMul
