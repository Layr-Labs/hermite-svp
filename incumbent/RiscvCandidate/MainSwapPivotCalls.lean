import RiscvCandidate.MainLovasz
import RiscvCandidate.SwapCycles

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def IsPivotCopy (block : CallBlock) : Prop :=
  block = .savePivot ∨ block = .saveCoefficient

theorem run_pivotCopyCall (block : CallBlock) (state : State) (k : Nat) (value : Int) (valueBits : Nat)
    (copy : IsPivotCopy block) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * callIndex block))
    (control : Control state k)
    (stored : StoresInt state (workSlot (leftIndex block k)) value)
    (valueBound : value.natAbs ≤ 2^valueBits) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ copyCallBudget valueBits + 12 ∧
      CallResult state finish block k value := by
  have properties : callTarget block = 520 ∧ block ≠ .compare ∧
      leftIndex block k ≠ destination block k ∧ (callInstructions block).length ≤ 12 := by
    rcases copy with rfl|rfl <;>
      simp [callTarget,leftIndex,destination,callInstructions] <;> omega
  have indices := call_indices block k bound
  have args := callEnd_arguments block state k control.index control.previous control.next
  have fields := callEnd_control block state pc
  have prepare := callEnd_effect block state
  obtain ⟨finish,steps,run,budget,result⟩ :=
    run_workCopyBounded (callEnd block state) (destination block k) (leftIndex block k) value valueBits
      (by simpa only [properties.1] using fields.1) (args.1 properties.2.1) args.2.1
      (prepare.frame _ indices.2.1 (by simp) stored)
      indices.1 indices.2.1 properties.2.2.1 valueBound (control.after prepare.main).stack
  refine ⟨finish,(callInstructions block).length+steps,(run_callSetup block state pc).thenDo run,
    by have h:=properties.2.2.2; omega,⟨result.stored,?_,?_⟩⟩
  · rw [result.pc,fields.2,return_aligned]
  · simpa using prepare.trans result.effect

/-- The jump at word 357 from the pivot division's return to the cached-square call at 321. -/
def pivotJumpEnd (state : State) : State := execInstrBr state (.JAL .x0 (BitVec.ofInt 21 (-144)))

set_option maxRecDepth 100000 in
theorem run_pivotJump (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 357)) :
    Runs Program.image state (pivotJumpEnd state) 1 1 := by
  apply ProgramNormalize.run_path [.JAL .x0 (BitVec.ofInt 21 (-144))] [357] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

set_option maxRecDepth 100000 in
theorem pivotJumpEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 357)) :
    (pivotJumpEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 321) ∧
    (∀ reg, (pivotJumpEnd state).getReg reg = state.getReg reg) ∧
    (∀ address, (pivotJumpEnd state).getMem address = state.getMem address) := by
  refine ⟨?_, fun reg => Axpy.jalZ_regs state _ reg, fun a => Axpy.jalZ_mem state _ a⟩
  simp [pivotJumpEnd, execInstrBr, MainOutput.pc_set, pc, signExtend21]

/-- The jump at word 329 from the square's return to the swap continuation at 360. -/
def squareJumpEnd (state : State) : State := execInstrBr state (.JAL .x0 124)

theorem run_squareJump (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 329)) :
    Runs Program.image state (squareJumpEnd state) 1 1 := by
  apply ProgramNormalize.run_path [.JAL .x0 124] [329] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem squareJumpEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 329)) :
    (squareJumpEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 360) ∧
    (∀ reg, (squareJumpEnd state).getReg reg = state.getReg reg) ∧
    (∀ address, (squareJumpEnd state).getMem address = state.getMem address) := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · simp [squareJumpEnd, execInstrBr, MainOutput.pc_set, pc, signExtend21]
  · intro reg; simp only [squareJumpEnd, execInstrBr, MainOutput.reg_pc, MainOutput.reg_set]
    by_cases h : reg = .x0
    · subst h; simp [MainOutput.reg_zero]
    · simp [h]

/-- Divide the retained Lovász numerator by the saved pivot, writing the new pivot
straight into its determinant slot, square it into its cache slot 210+k, then continue
at the swap continuation at 360. -/
theorem run_pivotDivideCall (state : State) (k : Nat) (num den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 351))
    (control : Control state k)
    (numeratorStored : StoresInt state (workSlot 278) num)
    (denominatorStored : StoresInt state (workSlot 273) den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (numBound : num.natAbs ≤ 2 ^ (2*denBits)) (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0 < den)
    (quotientBound : (num/den).natAbs ≤ 2 ^ denBits) (divisible : den ∣ num) (nonzero : num ≠ 0) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ swapPivotDivisionBudget k denBits + 7 + swapPivotSquareBudget denBits ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 360) ∧
      StoresInt finish (workSlot (192+k)) (num/den) ∧
      StoresInt finish (workSlot (210+k)) (num/den*(num/den)) ∧
      WorkEffect state finish [192+k,280,281,210+k] ∧ ExactDiv.Prepared finish 273 den := by
  have args := callEnd_arguments .pivotDivide state k control.index control.previous control.next
  have fields := callEnd_control .pivotDivide state pc
  have prepare := callEnd_effect .pivotDivide state
  have absBound : num.natAbs / den.natAbs ≤ 2 ^ denBits := by
    rw [Int.natAbs_ediv] at quotientBound
    exact (Nat.le_add_right _ _).trans quotientBound
  obtain ⟨finish,steps,cycles,run,budget,result,prepared⟩ :=
    ExactDiv.run_workExactDiv (callEnd .pivotDivide state) (192+k) 278 273 num den denBits denBits fields.1
      (args.1 (by decide)) args.2.1 (args.2.2 (by decide) (by decide))
      (prepare.frame _ (by decide) (by simp) numeratorStored)
      (prepare.frame _ (by decide) (by simp) denominatorStored)
      (by omega) (by decide) (by decide) (by omega) (by omega)
      denBound absBound positive divisible
  change cycles ≤ swapPivotDivisionBudget k denBits at budget
  have rpc : finish.pc = BitVec.ofNat 64 (4096 + 4 * 357) := by
    rw [result.pc,fields.2,return_aligned]
    rfl
  have jf := pivotJumpEnd_fields finish rpc
  have jumpEffect : WorkEffect finish (pivotJumpEnd finish) [] :=
    WorkEffect.of_memory (fun reg _ => jf.2.1 reg) jf.2.2
  have effect1 : WorkEffect state (pivotJumpEnd finish) [192+k,280,281] := by
    simpa using (prepare.trans result.effect).trans jumpEffect
  have stored1 : StoresInt (pivotJumpEnd finish) (workSlot (192+k)) (num/den) :=
    result.stored.frame (fun _ _ => jf.2.2 _)
  obtain ⟨s2,t2,c2,run2,budget2,result2⟩ :=
    run_mulCall .pivotSquare (pivotJumpEnd finish) k (num/den) (num/den) denBits denBits
      (by simp [IsMul]) bound jf.1 (control.after effect1.main) stored1 stored1
      quotientBound quotientBound (by unfold gramDetBits at denBitsCap; omega)
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 329) := result2.pc
  have sf := squareJumpEnd_fields s2 pc2
  have squareEffect : WorkEffect s2 (squareJumpEnd s2) [] :=
    WorkEffect.of_memory (fun reg _ => sf.2.1 reg) sf.2.2
  have effect2 : WorkEffect (pivotJumpEnd finish) (squareJumpEnd s2) [210+k] := by
    simpa [destination] using result2.effect.trans squareEffect
  have effect := effect1.trans effect2
  refine ⟨squareJumpEnd s2,6+steps+1+t2+1,6+cycles+1+c2+1,
    ((((run_callSetup .pivotDivide state pc).thenDo run).thenDo (run_pivotJump finish rpc)).thenDo run2).thenDo
      (run_squareJump s2 pc2),by unfold swapPivotSquareBudget; omega,
    sf.1,effect2.frame _ (by omega) (by simp) stored1,
    (show StoresInt s2 (workSlot (210+k)) (num/den*(num/den)) from result2.stored).frame (fun _ _ => sf.2.2 _),
    by simpa using effect,?_⟩
  have p1 := (prepared nonzero).frame (fun _ _ => jf.2.2 _) (fun _ _ => jf.2.2 _)
  exact p1.frame (effect2.memory 273 (by decide) (by simp; omega))
    (effect2.memory 281 (by decide) (by simp; omega))

end HermiteSVP.RiscvCandidate.MainLovasz
