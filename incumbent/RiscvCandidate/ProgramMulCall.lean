import RiscvCandidate.ProgramMulResult
import RiscvCandidate.ProgramFrameSpec
import RiscvCandidate.MulFast4
import RiscvCandidate.ProgramFast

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

/-- The callable signed multiplication routine: a jump at `mulIndex` into the
`mul64` block, which multiplies through packed 64-bit words (`MUL`/`MULHU`),
writes the canonical product into the destination slot and returns through
`x1`. The output must be separate from both operands. -/
def multiplicationCallBudget (leftCount rightCount : Nat) : Nat :=
  MulWide.mul64Cycles leftCount rightCount + 1

theorem mul64Cycles_far (l r : Nat) (h : 9 ≤ l ∨ 9 ≤ r) :
    MulWide.mul64Cycles l r = MulWide.mul64SlowCycles l r + 17 := by
  unfold MulWide.mul64Cycles MulWide.mwCycles MulWide.bigCycles MulWide.b8Cycles
  have h1 : ¬(l ≤ 2 ∧ r ≤ 2) := by omega
  have h2 : ¬(l ≤ 4 ∧ r ≤ 4 ∧ (l ≤ 2 ∨ r ≤ 2)) := by omega
  have h3 : ¬(l ≤ 4 ∧ r ≤ 4) := by omega
  have h4 : ¬(l ≤ 6 ∧ r ≤ 6) := by omega
  simp only [h1, h2, h3, h4, h, ↓reduceIte]

theorem mul64Cycles_step_l (l r : Nat) : MulWide.mul64Cycles l r ≤ MulWide.mul64Cycles (l + 1) r := by
  by_cases h : l ≤ 8 ∧ r ≤ 8
  · obtain ⟨h1, h2⟩ := h
    interval_cases l <;> interval_cases r <;> decide
  · rw [mul64Cycles_far l r (by omega), mul64Cycles_far (l + 1) r (by omega)]
    unfold MulWide.mul64SlowCycles
    have a : (l + 1) / 2 ≤ (l + 1 + 1) / 2 := Nat.div_le_div_right (by omega)
    have c := Nat.mul_le_mul a (le_refl ((r + 1) / 2))
    rw [Nat.mul_assoc 20, Nat.mul_assoc 20]
    omega

theorem mul64Cycles_step_r (l r : Nat) : MulWide.mul64Cycles l r ≤ MulWide.mul64Cycles l (r + 1) := by
  by_cases h : l ≤ 8 ∧ r ≤ 8
  · obtain ⟨h1, h2⟩ := h
    interval_cases l <;> interval_cases r <;> decide
  · rw [mul64Cycles_far l r (by omega), mul64Cycles_far l (r + 1) (by omega)]
    unfold MulWide.mul64SlowCycles
    have b : (r + 1) / 2 ≤ (r + 1 + 1) / 2 := Nat.div_le_div_right (by omega)
    have c := Nat.mul_le_mul (le_refl ((l + 1) / 2)) b
    rw [Nat.mul_assoc 20, Nat.mul_assoc 20]
    omega

theorem multiplicationCallBudget_mono {l r lmax rmax : Nat}
    (left : l ≤ lmax) (right : r ≤ rmax) :
    multiplicationCallBudget l r ≤ multiplicationCallBudget lmax rmax := by
  unfold multiplicationCallBudget
  have hl : MulWide.mul64Cycles l r ≤ MulWide.mul64Cycles lmax r := by
    induction lmax, left using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (mul64Cycles_step_l n r)
  have hr : MulWide.mul64Cycles lmax r ≤ MulWide.mul64Cycles lmax rmax := by
    induction rmax, right using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (mul64Cycles_step_r lmax n)
  omega

set_option maxRecDepth 10000 in
theorem jump_mul64 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * Program.mulIndex)) :
    Runs Program.image state (execInstrBr state (.JAL .x0 6916)) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 707 (.base (.JAL .x0 6916))
    (by decide) pc (by rfl)) (by rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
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
  let s1 := execInstrBr state (.JAL .x0 6916)
  have run1 := jump_mul64 state pc
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2436) := by
    simp [s1, execInstrBr, MachineState.setPC, signExtend21, pc, Program.mulIndex]
  have regs1 : ∀ reg, s1.getReg reg = state.getReg reg := by
    intro reg; cases reg <;> simp [s1, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
  have mem1 : ∀ x, s1.getMem x = state.getMem x := fun _ => rfl
  obtain ⟨finish, steps, cycles, run2, budget, stored, rpc, rregs, rmem⟩ :=
    MulWide.run_mul64 s1 (state.getReg .x10) (state.getReg .x11) (state.getReg .x12)
      leftSign rightSign leftDigits rightDigits destinationSafe leftSafe rightSafe leftDisjoint
      rightDisjoint fit pc1 (regs1 _) (regs1 _) (regs1 _)
      (MulWide.stores_congr mem1 _ _ _ leftStored) (MulWide.stores_congr mem1 _ _ _ rightStored)
  refine ⟨finish, 1 + steps, 1 + cycles, run1.thenDo run2, by unfold multiplicationCallBudget; omega,
    ⟨stored, ?_, ?_, ?_, ?_⟩⟩
  · rw [rpc, regs1]
  · rw [rregs .x2 (by simp [MulWide.MulScratch]), regs1]
  · intro i
    have h : ¬ MulWide.MulScratch (savedReg i.val) := by
      fin_cases i <;> simp [MulWide.MulScratch, savedReg, savedRegisters]
    rw [rregs _ h, regs1]
  · intro address outside _
    rw [rmem address outside, mem1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The same call entered directly at the `mul64` block (word 2436), without the hop at 707. -/
theorem run_mulDirect (state : State) (leftSign rightSign : Bool)
    (leftDigits rightDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2436))
    (fit : leftDigits.length + rightDigits.length ≤ Program.limbCapacity)
    (destinationSafe : SlotSafe (state.getReg .x10))
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftStored : Stores state (state.getReg .x11) leftSign leftDigits)
    (rightStored : Stores state (state.getReg .x12) rightSign rightDigits) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles + 1 ≤ multiplicationCallBudget leftDigits.length rightDigits.length ∧
      CallResult state finish leftSign rightSign leftDigits rightDigits := by
  obtain ⟨finish, steps, cycles, run2, budget, stored, rpc, rregs, rmem⟩ :=
    MulWide.run_mul64 state (state.getReg .x10) (state.getReg .x11) (state.getReg .x12)
      leftSign rightSign leftDigits rightDigits destinationSafe leftSafe rightSafe leftDisjoint
      rightDisjoint fit pc rfl rfl rfl leftStored rightStored
  refine ⟨finish, steps, cycles, run2, by unfold multiplicationCallBudget; omega,
    ⟨stored, rpc, ?_, ?_, ?_⟩⟩
  · rw [rregs .x2 (by simp [MulWide.MulScratch])]
  · intro i
    have h : ¬ MulWide.MulScratch (savedReg i.val) := by
      fin_cases i <;> simp [MulWide.MulScratch, savedReg, savedRegisters]
    rw [rregs _ h]
  · intro address outside _
    rw [rmem address outside]

theorem multiplication_call_cycle_bound : 1120577 ≤ 2^21 := by decide

end HermiteSVP.RiscvCandidate.ProgramMul
