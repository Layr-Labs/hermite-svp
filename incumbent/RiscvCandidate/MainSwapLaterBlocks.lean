import RiscvCandidate.MainSwapRowsEntry

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Block
  | mulPrevious | mulCoefficient | sum | dividePrevious
  | mulNext | mulCoefficientCurrent | difference | divideCurrent
  deriving DecidableEq

def callIndex : Block → Nat
  | .mulPrevious => 3683 | .mulCoefficient => 451 | .sum => 455 | .mulNext => 460
  | .mulCoefficientCurrent => 464 | .dividePrevious => 468 | .difference => 472
  | .divideCurrent => 477
def callTarget : Block → Nat
  | .mulPrevious | .mulCoefficient | .mulNext | .mulCoefficientCurrent => 2436
  | .sum | .difference => 1712 | .dividePrevious | .divideCurrent => 3291
/-- Call setups: the slot pointers of the active row live in `x25`..`x28` (`Pointers`). -/
def instructions : Block → List Instr
  | .mulPrevious => [.LUI .x10 512,.ADDI .x11 .x25 0,.ADDI .x12 .x27 0,.JAL .x1 (BitVec.ofInt 21 (-5000))]
  | .mulCoefficient => [.LUI .x10 513,.LUI .x11 530,.ADDI .x12 .x28 0,.JAL .x1 7928]
  | .sum => [.LUI .x10 514,.LUI .x11 512,.LUI .x12 513,.ADDI .x13 .x0 0,.JAL .x1 5012]
  | .mulNext => [.LUI .x10 512,.ADDI .x11 .x26 0,.ADDI .x12 .x28 0,.JAL .x1 7892]
  | .mulCoefficientCurrent => [.LUI .x10 513,.LUI .x11 530,.ADDI .x12 .x27 0,.JAL .x1 7876]
  | .dividePrevious => [.ADDI .x10 .x28 0,.LUI .x11 514,.LUI .x12 529,.JAL .x1 11280]
  | .difference => [.LUI .x10 514,.LUI .x11 512,.LUI .x12 513,.ADDI .x13 .x0 1,.JAL .x1 4944]
  | .divideCurrent => [.ADDI .x10 .x27 0,.LUI .x11 514,.LUI .x12 529,.JAL .x1 11244]

/-- Slot pointers of later row `i` kept in registers across the calls. -/
structure Pointers (state : State) (k i : Nat) : Prop where
  previous : state.getReg .x25 = workSlot (192+(k-1))
  next : state.getReg .x26 = workSlot (192+(k+1))
  current : state.getReg .x27 = workSlot (64+8*i+k)
  low : state.getReg .x28 = workSlot (64+8*i+(k-1))
  stride : state.getReg .x29 = BitVec.ofNat 64 32768

theorem Pointers.after {start finish : State} {k i : Nat} (ptr : Pointers start k i)
    (main : MainPreserved start finish) : Pointers finish k i := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [main .x25 (by simp [MainRegister])]; exact ptr.previous
  · rw [main .x26 (by simp [MainRegister])]; exact ptr.next
  · rw [main .x27 (by simp [MainRegister])]; exact ptr.current
  · rw [main .x28 (by simp [MainRegister])]; exact ptr.low
  · rw [main .x29 (by simp [MainRegister])]; exact ptr.stride

def callEnd (block : Block) (state : State) : State := (instructions block).foldl execInstrBr state
def returnIndex (block : Block) : Nat := callIndex block+(instructions block).length
def destination (block : Block) (k i : Nat) : Nat :=
  match block with
  | .mulPrevious | .mulNext => 256
  | .mulCoefficient | .mulCoefficientCurrent => 257 | .sum | .difference => 258
  | .dividePrevious => 64+8*i+(k-1) | .divideCurrent => 64+8*i+k
def leftIndex (block : Block) (k i : Nat) : Nat :=
  match block with
  | .mulPrevious => 192+(k-1) | .mulNext => 192+(k+1)
  | .mulCoefficient | .mulCoefficientCurrent => 274 | .sum | .difference => 256
  | .dividePrevious | .divideCurrent => 258
def rightIndex (block : Block) (k i : Nat) : Nat :=
  match block with
  | .mulPrevious | .mulCoefficientCurrent => 64+8*i+k | .mulCoefficient | .mulNext => 64+8*i+(k-1)
  | .sum | .difference => 257 | .dividePrevious | .divideCurrent => 273

theorem jal1_reg (s : State) (off : BitVec 21) (r : Reg) (h : r ≠ .x1) :
    (execInstrBr s (.JAL .x1 off)).getReg r = s.getReg r := by
  cases r <;> simp_all [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
theorem jal1_x1 (s : State) (off : BitVec 21) :
    (execInstrBr s (.JAL .x1 off)).getReg .x1 = s.pc + 4 := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
theorem jal1_pc (s : State) (off : BitVec 21) :
    (execInstrBr s (.JAL .x1 off)).pc = s.pc + signExtend21 off := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg]
theorem jal1_mem (s : State) (off : BitVec 21) (a : BitVec 64) :
    (execInstrBr s (.JAL .x1 off)).getMem a = s.getMem a := rfl

theorem run_setup (block : Block) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*callIndex block)) :
    Runs Program.image state (callEnd block state) (instructions block).length (instructions block).length := by
  apply run_path (instructions block)
    ((List.range (instructions block).length).map (callIndex block+·)) state (by simp)
  · intro i; cases block <;> fin_cases i <;> rfl
  · intro i; cases block <;> fin_cases i <;> simp [instructions,callIndex,execInstrBr,pc_set,pc]
  · intro i; cases block <;> fin_cases i <;> simp [instructions,callIndex]
  · intro i; cases block <;> fin_cases i <;> rfl
  · intro i; cases block <;> fin_cases i <;> rfl

theorem callEnd_control (block : Block) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*callIndex block)) :
    (callEnd block state).pc=BitVec.ofNat 64 (4096+4*callTarget block) ∧
    (callEnd block state).getReg .x1=BitVec.ofNat 64 (4096+4*returnIndex block) := by
  cases block
  case mulPrevious =>
    simp only [callEnd,instructions,List.foldl_cons,List.foldl_nil]
    rw [jal1_pc, jal1_x1]
    simp only [execInstrBr,pc_set,callIndex,callTarget,returnIndex,instructions] at pc ⊢
    rw [pc]; constructor <;> decide
  all_goals simp [callEnd,instructions,callIndex,callTarget,returnIndex,
    execInstrBr,reg_pc,reg_set,pc_set,signExtend21,pc]

theorem callEnd_effect (block : Block) (state : State) : WorkEffect state (callEnd block state) [] := by
  apply WorkEffect.of_memory
  · intro reg saved
    cases block
    case mulPrevious =>
      simp only [callEnd,instructions,List.foldl_cons,List.foldl_nil]
      rw [jal1_reg _ _ _ (by
        rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      simp only [execInstrBr,reg_pc,reg_set]
      rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    all_goals
      simp only [callEnd,instructions,List.foldl_cons,List.foldl_nil,execInstrBr,reg_pc,reg_set]
    all_goals rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro address
    cases block
    case mulPrevious =>
      simp only [callEnd,instructions,List.foldl_cons,List.foldl_nil]
      rw [jal1_mem]; rfl
    all_goals rfl

def IsMul (block : Block) : Prop :=
  block=.mulPrevious ∨ block=.mulCoefficient ∨ block=.mulNext ∨ block=.mulCoefficientCurrent
def IsDivision (block : Block) : Prop := block=.dividePrevious ∨ block=.divideCurrent

theorem callEnd_arguments (block : Block) (state : State) (n k i : Nat)
    (control : MainSwapRows.Control state n k i) (ptr : Pointers state k i) :
    (callEnd block state).getReg .x10=workSlot (destination block k i) ∧
    (callEnd block state).getReg .x11=workSlot (leftIndex block k i) ∧
    (callEnd block state).getReg .x12=workSlot (rightIndex block k i) := by
  have index:=control.index
  have previous:=control.previous
  have next:=control.next
  have column:=control.column
  have p1:=ptr.previous
  have p2:=ptr.next
  have p3:=ptr.current
  have p4:=ptr.low
  cases block <;>
    simp [callEnd,instructions,destination,leftIndex,rightIndex,execInstrBr,
      reg_pc,reg_set,p1,p2,p3,p4,signExtend12]
  all_goals simp [workSlot,indexedSlot,Program.basisBase]

theorem callEnd_flag (state : State) :
    (callEnd .sum state).getReg .x13 = ProgramAddSubFrame.signWord false ∧
    (callEnd .difference state).getReg .x13 = ProgramAddSubFrame.signWord true := by
  simp [callEnd,instructions,execInstrBr,reg_pc,reg_set,ProgramAddSubFrame.signWord,signExtend12]

theorem return_aligned (block : Block) :
    BitVec.ofNat 64 (4096+4*returnIndex block) &&& ~~~(1#64)=
      BitVec.ofNat 64 (4096+4*returnIndex block) := by cases block <;> rfl

structure CallResult (start finish : State) (block : Block) (k i : Nat) (value : Int) : Prop where
  stored : StoresInt finish (workSlot (destination block k i)) value
  pc : finish.pc=BitVec.ofNat 64 (4096+4*returnIndex block)
  effect : WorkEffect start finish [destination block k i]

theorem indices (block : Block) (k i : Nat) (hk : k<8) (hi : i<8) :
    destination block k i<280 ∧ leftIndex block k i<280 ∧ rightIndex block k i<280 ∧
      leftIndex block k i≠destination block k i ∧ rightIndex block k i≠destination block k i := by
  cases block <;> simp [destination,leftIndex,rightIndex] <;> omega

end HermiteSVP.RiscvCandidate.MainSwapLater
