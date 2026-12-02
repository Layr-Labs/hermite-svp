import RiscvCandidate.MainSwapRowsEntry

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Block
  | mulPrevious | mulCoefficient | sum | dividePrevious
  | mulNext | mulCoefficientCurrent | difference | divideCurrent | storePrevious
  deriving DecidableEq

def callIndex : Block → Nat
  | .mulPrevious => 420 | .mulCoefficient => 430 | .sum => 438 | .dividePrevious => 442
  | .mulNext => 446 | .mulCoefficientCurrent => 456 | .difference => 464
  | .divideCurrent => 468 | .storePrevious => 476
def callTarget : Block → Nat
  | .storePrevious => 520
  | .mulPrevious | .mulCoefficient | .mulNext | .mulCoefficientCurrent => 707
  | .sum => 586 | .difference => 588 | .dividePrevious | .divideCurrent => 1377
def instructions : Block → List Instr
  | .mulPrevious =>
    [.LUI .x10 512,.SLLI .x11 .x20 12,.LUI .x15 448,.ADD .x11 .x11 .x15,
     .SLLI .x12 .x21 3,.ADD .x12 .x12 .x19,.SLLI .x12 .x12 12,.LUI .x15 320,.ADD .x12 .x12 .x15,.JAL .x1 1112]
  | .mulCoefficient =>
    [.LUI .x10 513,.LUI .x11 530,
     .SLLI .x12 .x21 3,.ADD .x12 .x12 .x20,.SLLI .x12 .x12 12,.LUI .x15 320,.ADD .x12 .x12 .x15,.JAL .x1 1080]
  | .sum => [.LUI .x10 514,.LUI .x11 512,.LUI .x12 513,.JAL .x1 580]
  | .dividePrevious => [.LUI .x10 533,.LUI .x11 514,.LUI .x12 529,.JAL .x1 3728]
  | .mulNext =>
    [.LUI .x10 512,.SLLI .x11 .x24 12,.LUI .x15 448,.ADD .x11 .x11 .x15,
     .SLLI .x12 .x21 3,.ADD .x12 .x12 .x20,.SLLI .x12 .x12 12,.LUI .x15 320,.ADD .x12 .x12 .x15,.JAL .x1 1008]
  | .mulCoefficientCurrent =>
    [.LUI .x10 513,.LUI .x11 530,
     .SLLI .x12 .x21 3,.ADD .x12 .x12 .x19,.SLLI .x12 .x12 12,.LUI .x15 320,.ADD .x12 .x12 .x15,.JAL .x1 976]
  | .difference => [.LUI .x10 514,.LUI .x11 512,.LUI .x12 513,.JAL .x1 484]
  | .divideCurrent =>
    [.SLLI .x10 .x21 3,.ADD .x10 .x10 .x19,.SLLI .x10 .x10 12,.LUI .x15 320,.ADD .x10 .x10 .x15,
     .LUI .x11 514,.LUI .x12 529,.JAL .x1 3608]
  | .storePrevious =>
    [.SLLI .x10 .x21 3,.ADD .x10 .x10 .x20,.SLLI .x10 .x10 12,
     .LUI .x15 320,.ADD .x10 .x10 .x15,.LUI .x11 533,.JAL .x1 152]
def callEnd (block : Block) (state : State) : State := (instructions block).foldl execInstrBr state
def returnIndex (block : Block) : Nat := callIndex block+(instructions block).length
def destination (block : Block) (k i : Nat) : Nat :=
  match block with
  | .mulPrevious | .mulNext => 256
  | .mulCoefficient | .mulCoefficientCurrent => 257 | .sum | .difference => 258
  | .dividePrevious => 277 | .divideCurrent => 64+8*i+k
  | .storePrevious => 64+8*i+(k-1)
def leftIndex (block : Block) (k i : Nat) : Nat :=
  match block with
  | .mulPrevious => 192+(k-1) | .mulNext => 192+(k+1)
  | .mulCoefficient | .mulCoefficientCurrent => 274 | .sum | .difference => 256
  | .dividePrevious | .divideCurrent => 258 | .storePrevious => 277
def rightIndex (block : Block) (k i : Nat) : Nat :=
  match block with
  | .mulPrevious | .mulCoefficientCurrent => 64+8*i+k | .mulCoefficient | .mulNext => 64+8*i+(k-1)
  | .sum | .difference => 257 | .dividePrevious | .divideCurrent => 273 | _ => 0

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
  cases block <;> simp [callEnd,instructions,callIndex,callTarget,returnIndex,
    execInstrBr,reg_pc,reg_set,pc_set,signExtend21,pc]

theorem callEnd_effect (block : Block) (state : State) : WorkEffect state (callEnd block state) [] := by
  apply WorkEffect.of_memory
  · intro reg saved
    cases block <;>
      simp only [callEnd,instructions,List.foldl_cons,List.foldl_nil,execInstrBr,reg_pc,reg_set]
    all_goals rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro address; cases block <;> rfl

def IsCopy (block : Block) : Prop := block=.storePrevious
def IsMul (block : Block) : Prop :=
  block=.mulPrevious ∨ block=.mulCoefficient ∨ block=.mulNext ∨ block=.mulCoefficientCurrent
def IsDivision (block : Block) : Prop := block=.dividePrevious ∨ block=.divideCurrent

theorem callEnd_arguments (block : Block) (state : State) (n k i : Nat)
    (control : MainSwapRows.Control state n k i) :
    (callEnd block state).getReg .x10=workSlot (destination block k i) ∧
    (callEnd block state).getReg .x11=workSlot (leftIndex block k i) ∧
    (¬IsCopy block → (callEnd block state).getReg .x12=workSlot (rightIndex block k i)) := by
  have index:=control.index
  have previous:=control.previous
  have next:=control.next
  have column:=control.column
  cases block <;>
    simp [callEnd,instructions,destination,leftIndex,rightIndex,IsCopy,execInstrBr,
      reg_pc,reg_set,index,previous,next,column,MainLovasz.determinant_calc,
      MainLovasz.coefficient_calc,MainLovasz.coefficient_calc_flat]
  all_goals simp [workSlot,indexedSlot,Program.basisBase]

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
