import RiscvCandidate.ProgramMulBody
import RiscvCandidate.ProgramFrameSpec

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramFrame144

structure CallResult (initial finish : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat) : Prop where
  stored : ∃ outSign outDigits, Stores finish (initial.getReg .x10) outSign outDigits ∧
    signedLimbValue outSign outDigits =
      signedLimbValue leftSign leftDigits * signedLimbValue rightSign rightDigits ∧
    outDigits.length ≤ leftDigits.length + rightDigits.length
  pc : finish.pc = initial.getReg .x1 &&& ~~~(1#64)
  sp : finish.getReg .x2 = initial.getReg .x2
  saved : ∀ i : Fin 17, finish.getReg (savedReg i.val) = initial.getReg (savedReg i.val)
  frame : ∀ address, OutsideSlot (initial.getReg .x10) address →
    (∀ i < 17, address ≠ wordAddress (frameBase initial) (8 * i)) →
    finish.getMem address = initial.getMem address

/-- The actual callable signed multiplication routine, including its 144-byte
stack frame, both zero paths, all nested digit loops, normalization and return.
The output must be separate from both operands and the active stack frame.
The two input slots may coincide. -/
def multiplicationCallBudget (leftCount rightCount : Nat) : Nat :=
  coreCycles leftCount rightCount + 8 * (leftCount + rightCount) + 64

theorem multiplicationCallBudget_mono {l r lmax rmax : Nat}
    (left : l ≤ lmax) (right : r ≤ rmax) :
    multiplicationCallBudget l r ≤ multiplicationCallBudget lmax rmax := by
  unfold multiplicationCallBudget coreCycles
  gcongr

theorem run_mul (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.mulIndex))
    (fit : leftDigits.length + rightDigits.length ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (state.getReg .x10))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (stackSafe : RegionSafe (frameBase state) 144)
    (stackDestination : RegionsDisjoint (frameBase state) 144
      (state.getReg .x10) Program.integerBytes)
    (stackLeft : RegionsDisjoint (frameBase state) 144 (state.getReg .x11) Program.integerBytes)
    (stackRight : RegionsDisjoint (frameBase state) 144 (state.getReg .x12) Program.integerBytes)
    (leftStored : Stores state (state.getReg .x11) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x12) rightSign rightDigits) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ multiplicationCallBudget leftDigits.length rightDigits.length ∧
      CallResult state finish leftSign rightSign leftDigits rightDigits := by
  let start := saveEnd state
  have arguments (reg : Reg) (notSp : reg ≠ .x2) : start.getReg reg = state.getReg reg :=
    saveEnd_registers state reg notSp
  have preserveSlot (base : BitVec 64) (safe : SlotSafe base)
      (disjoint : RegionsDisjoint (frameBase state) 144 base Program.integerBytes)
      (offset : Nat) (inside : offset < Program.integerBytes) :
      start.getMem (wordAddress base offset) = state.getMem (wordAddress base offset) := by
    apply saveEnd_memory_frame
    intro i hi
    exact wordAddress_separate safe stackSafe disjoint.symm offset (8 * i) inside (by omega)
  have first : Stores start (start.getReg .x11) leftSign leftDigits := by
    rw [arguments .x11 (by decide)]
    exact stored_frame leftStored (preserveSlot _ leftSafe stackLeft)
  have second : Stores start (start.getReg .x12) rightSign rightDigits := by
    rw [arguments .x12 (by decide)]
    exact stored_frame rightStored (preserveSlot _ rightSafe stackRight)
  have startPC : start.pc = BitVec.ofNat 64 (4096 + 4 * 725) := by
    rw [saveEnd_pc, pc]
    rfl
  obtain ⟨middle, bodySteps, bodyCycles, bodyRun, budget, result⟩ :=
    run_body start leftSign rightSign leftDigits rightDigits startPC fit
      (by rw [arguments .x10 (by decide)]; exact destinationSafe)
      (by rw [arguments .x11 (by decide)]; exact leftSafe)
      (by rw [arguments .x12 (by decide)]; exact rightSafe)
      (by rw [arguments .x11 (by decide), arguments .x10 (by decide)]; exact leftDisjoint)
      (by rw [arguments .x12 (by decide), arguments .x10 (by decide)]; exact rightDisjoint)
      first second
  have intact : Intact state middle := by
    refine ⟨result.sp.trans (saveEnd_sp state), ?_⟩
    intro i
    rw [result.frame _ (by
      rw [arguments .x10 (by decide)]
      exact outside_slot_from_disjoint stackSafe destinationSafe stackDestination (8 * i.val) (by omega))]
    exact saveEnd_saved state stackSafe i
  refine ⟨returnEnd middle, 18 + bodySteps + 19, 18 + bodyCycles + 19,
    run_framed state middle 707 779 bodySteps bodyCycles
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) pc result.pc stackSafe intact bodyRun,
    by unfold multiplicationCallBudget; omega, ?_, intact_return_pc state middle intact, intact_return_sp state middle intact,
    intact_return_saved state middle intact, ?_⟩
  · obtain ⟨outSign, outDigits, canonical, value, length⟩ := result.stored
    refine ⟨outSign, outDigits, ?_, value, length⟩
    have stored : Stores (returnEnd middle) (start.getReg .x10) outSign outDigits :=
      stored_frame canonical (by
        intro offset inside
        change (returnEnd middle).mem _ = middle.mem _
        rw [returnEnd_memory])
    simpa only [arguments .x10 (by decide)] using stored
  · intro address outside outsideStack
    change (returnEnd middle).mem address = state.mem address
    rw [returnEnd_memory]
    change middle.getMem address = state.getMem address
    rw [result.frame address (by rwa [arguments .x10 (by decide)])]
    exact saveEnd_memory_frame state address outsideStack

theorem multiplication_call_cycle_bound : 1120577 ≤ 2^21 := by decide

end HermiteSVP.RiscvCandidate.ProgramMul
