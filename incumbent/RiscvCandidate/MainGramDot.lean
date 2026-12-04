import RiscvCandidate.MainGramSign
import RiscvCandidate.ProgramFast

/-! One concrete multiplication-and-accumulation iteration of the Gram loop. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramDotMulEnd (state : State) : State := execInstrBr state (.MUL .x6 .x6 .x7)
def gramDotTailInstructions : List Instr :=
  [.ADD .x22 .x22 .x6, .ADDI .x21 .x21 1, .BLTU .x21 .x18 (-84)]
def gramDotTailEnd (state : State) : State :=
  gramDotTailInstructions.foldl execInstrBr (gramDotMulEnd state)

theorem run_gramDotTail (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 63)) :
    Runs Program.image state (gramDotTailEnd state) 4 7 := by
  have multiply : Runs Program.image state (gramDotMulEnd state) 1 4 :=
    Runs.ordinary (fetch_fast _ _ 63 (.base (.MUL .x6 .x6 .x7)) (by decide) pc rfl) rfl
  have rest : Runs Program.image (gramDotMulEnd state) (gramDotTailEnd state) 3 3 := by
    apply run_path gramDotTailInstructions [64,65,66] (gramDotMulEnd state) rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [gramDotTailInstructions, gramDotMulEnd, execInstrBr, MachineState.setPC, pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  exact multiply.thenDo rest

theorem gramDotTailEnd_fields (state : State) (n index : Nat) (left right sum : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 63))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (counter : state.getReg .x21 = BitVec.ofNat 64 index)
    (leftReg : state.getReg .x6 = BitVec.ofInt 64 left)
    (rightReg : state.getReg .x7 = BitVec.ofInt 64 right)
    (sumReg : state.getReg .x22 = BitVec.ofInt 64 sum)
    (hn : n ≤ 8) (hi : index < n) :
    (gramDotTailEnd state).pc = BitVec.ofNat 64 (4096 + 4 * if index + 1 < n then 45 else 67) ∧
    (gramDotTailEnd state).getReg .x21 = BitVec.ofNat 64 (index + 1) ∧
    (gramDotTailEnd state).getReg .x22 = BitVec.ofInt 64 (sum + left * right) ∧
    (∀ address, (gramDotTailEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x21 → reg ≠ .x22 →
      (gramDotTailEnd state).getReg reg = state.getReg reg) := by
  have test : (BitVec.ofNat 64 index + signExtend12 (1#12)).ult (BitVec.ofNat 64 n) =
      decide (index + 1 < n) := by
    change (BitVec.ofNat 64 index + BitVec.ofNat 64 1).ult (BitVec.ofNat 64 n) = _
    rw [← BitVec.ofNat_add]
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : index + 1 < 2^64), Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have dimRaw : state.regs .x18 = BitVec.ofNat 64 n := dimension
  have countRaw : state.regs .x21 = BitVec.ofNat 64 index := counter
  have leftRaw : state.regs .x6 = BitVec.ofInt 64 left := leftReg
  have rightRaw : state.regs .x7 = BitVec.ofInt 64 right := rightReg
  have sumRaw : state.regs .x22 = BitVec.ofInt 64 sum := sumReg
  by_cases more : index + 1 < n <;>
    simp [gramDotTailEnd, gramDotTailInstructions, gramDotMulEnd, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.getMem,
      pc, dimRaw, countRaw, leftRaw, rightRaw, sumRaw, test, more,
      BitVec.ofNat_add, BitVec.ofInt_add, BitVec.ofInt_mul] <;>
    repeat' constructor
  all_goals first | rfl | (intro reg h6 h21 h22; cases reg <;> simp_all)

def gramDotEnd (state : State) : State :=
  gramDotTailEnd (gramReadEnd true (gramReadEnd false state))

theorem gramReads_fields (state : State) (row col index : Nat) (left right : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 45))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (counter : state.getReg .x21 = BitVec.ofNat 64 index)
    (leftStored : InitialWordStored state (basisSlot row index) left)
    (rightStored : InitialWordStored state (basisSlot col index) right) :
    (gramReadEnd true (gramReadEnd false state)).pc = BitVec.ofNat 64 (4096 + 4 * 63) ∧
    (gramReadEnd true (gramReadEnd false state)).getReg .x6 = BitVec.ofInt 64 left ∧
    (gramReadEnd true (gramReadEnd false state)).getReg .x7 = BitVec.ofInt 64 right ∧
    (∀ address, (gramReadEnd true (gramReadEnd false state)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x15 →
      (gramReadEnd true (gramReadEnd false state)).getReg reg = state.getReg reg) := by
  have first := gramReadEnd_fields false state row index left pc rowReg counter leftStored
  have nextStored : InitialWordStored (gramReadEnd false state) (basisSlot col index) right :=
    rightStored.frame (fun offset inside => first.2.2.1 _)
  have nextCol : (gramReadEnd false state).getReg .x20 = BitVec.ofNat 64 col :=
    (first.2.2.2 .x20 (by decide) (by decide) (by decide) (by decide)).trans colReg
  have nextIndex : (gramReadEnd false state).getReg .x21 = BitVec.ofNat 64 index :=
    (first.2.2.2 .x21 (by decide) (by decide) (by decide) (by decide)).trans counter
  have second := gramReadEnd_fields true (gramReadEnd false state) col index right
    first.1 nextCol nextIndex nextStored
  refine ⟨second.1, ?_, second.2.1, ?_, ?_⟩
  · exact (second.2.2.2 .x6 (by decide) (by decide) (by decide) (by decide)).trans first.2.1
  · intro address
    exact (second.2.2.1 address).trans (first.2.2.1 address)
  · intro reg h5 h6 h7 h8 h15
    exact (second.2.2.2 reg h5 h15 h7 h8).trans (first.2.2.2 reg h5 h15 h6 h7)

theorem run_gramDot (state : State) (row col index : Nat) (left right : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 45))
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (counter : state.getReg .x21 = BitVec.ofNat 64 index)
    (rowBound : row < 8) (colBound : col < 8) (indexBound : index < 8)
    (leftStored : InitialWordStored state (basisSlot row index) left)
    (rightStored : InitialWordStored state (basisSlot col index) right) :
    ∃ steps cycles, Runs Program.image state (gramDotEnd state) steps cycles ∧ cycles ≤ 25 := by
  have first := gramReadEnd_fields false state row index left pc rowReg counter leftStored
  have firstRun := run_gramRead false state row index left pc rowReg counter rowBound indexBound leftStored
  have nextStored : InitialWordStored (gramReadEnd false state) (basisSlot col index) right :=
    rightStored.frame (fun offset inside => first.2.2.1 _)
  have nextCol : (gramReadEnd false state).getReg .x20 = BitVec.ofNat 64 col :=
    (first.2.2.2 .x20 (by decide) (by decide) (by decide) (by decide)).trans colReg
  have nextIndex : (gramReadEnd false state).getReg .x21 = BitVec.ofNat 64 index :=
    (first.2.2.2 .x21 (by decide) (by decide) (by decide) (by decide)).trans counter
  have secondRun := run_gramRead true (gramReadEnd false state) col index right
    first.1 nextCol nextIndex colBound indexBound nextStored
  have fields := gramReads_fields state row col index left right pc rowReg colReg counter leftStored rightStored
  have tailRun := run_gramDotTail (gramReadEnd true (gramReadEnd false state)) fields.1
  refine ⟨_, _, firstRun.thenDo secondRun |>.thenDo tailRun, ?_⟩
  split_ifs <;> omega

theorem gramDotEnd_fields (state : State) (n row col index : Nat) (left right sum : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 45))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col)
    (counter : state.getReg .x21 = BitVec.ofNat 64 index)
    (sumReg : state.getReg .x22 = BitVec.ofInt 64 sum)
    (leftStored : InitialWordStored state (basisSlot row index) left)
    (rightStored : InitialWordStored state (basisSlot col index) right)
    (hn : n ≤ 8) (hi : index < n) :
    (gramDotEnd state).pc = BitVec.ofNat 64 (4096 + 4 * if index + 1 < n then 45 else 67) ∧
    (gramDotEnd state).getReg .x21 = BitVec.ofNat 64 (index + 1) ∧
    (gramDotEnd state).getReg .x22 = BitVec.ofInt 64 (sum + left * right) ∧
    (∀ address, (gramDotEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x15 →
      reg ≠ .x21 → reg ≠ .x22 → (gramDotEnd state).getReg reg = state.getReg reg) := by
  have reads := gramReads_fields state row col index left right pc rowReg colReg counter leftStored rightStored
  have nextDim := (reads.2.2.2.2 .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans dimension
  have nextIndex := (reads.2.2.2.2 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans counter
  have nextSum := (reads.2.2.2.2 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sumReg
  have tailFields := gramDotTailEnd_fields (gramReadEnd true (gramReadEnd false state))
    n index left right sum reads.1 nextDim nextIndex reads.2.1 reads.2.2.1 nextSum hn hi
  refine ⟨tailFields.1, tailFields.2.1, tailFields.2.2.1, ?_, ?_⟩
  · intro address
    exact (tailFields.2.2.2.1 address).trans (reads.2.2.2.1 address)
  · intro reg h5 h6 h7 h8 h15 h21 h22
    exact (tailFields.2.2.2.2 reg h6 h21 h22).trans (reads.2.2.2.2 reg h5 h6 h7 h8 h15)

attribute [irreducible] gramDotMulEnd gramDotTailEnd gramDotEnd

end HermiteSVP.RiscvCandidate.MainExecution
