import RiscvCandidate.MainWorkDivision
import RiscvCandidate.MainOutputBlocks

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive CallBlock
  | adjacent | coefficientSquare | sum | timesDeltaDenominator | pivotSquare | timesDeltaNumerator | compare
  | savePivot | saveCoefficient | pivotDivide | pivotCopy
  deriving DecidableEq

def callIndex : CallBlock → Nat
  | .adjacent => 293 | .coefficientSquare => 301 | .sum => 313 | .timesDeltaDenominator => 317
  | .pivotSquare => 321 | .timesDeltaNumerator => 329 | .compare => 333 | .savePivot => 339
  | .saveCoefficient => 344 | .pivotDivide => 351 | .pivotCopy => 355

def callTarget : CallBlock → Nat
  | .adjacent | .coefficientSquare | .timesDeltaDenominator | .pivotSquare | .timesDeltaNumerator => 707
  | .sum => 586 | .compare => 566 | .savePivot | .saveCoefficient | .pivotCopy => 520
  | .pivotDivide => 836

def callInstructions : CallBlock → List Instr
  | .adjacent =>
    [.LUI .x10 512, .SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15,
     .SLLI .x12 .x20 12, .LUI .x15 448, .ADD .x12 .x12 .x15, .JAL .x1 1628]
  | .coefficientSquare =>
    [.LUI .x10 513, .SLLI .x11 .x19 3, .ADD .x11 .x11 .x20, .SLLI .x11 .x11 12,
     .LUI .x15 320, .ADD .x11 .x11 .x15, .SLLI .x12 .x19 3, .ADD .x12 .x12 .x20,
     .SLLI .x12 .x12 12, .LUI .x15 320, .ADD .x12 .x12 .x15, .JAL .x1 1580]
  | .sum => [.LUI .x10 534, .LUI .x11 512, .LUI .x12 513, .JAL .x1 1080]
  | .timesDeltaDenominator => [.LUI .x10 514, .LUI .x11 534, .LUI .x12 541, .JAL .x1 1548]
  | .pivotSquare =>
    [.LUI .x10 512, .SLLI .x11 .x19 12, .LUI .x15 448, .ADD .x11 .x11 .x15,
     .SLLI .x12 .x19 12, .LUI .x15 448, .ADD .x12 .x12 .x15, .JAL .x1 1516]
  | .timesDeltaNumerator => [.LUI .x10 515, .LUI .x11 512, .LUI .x12 540, .JAL .x1 1500]
  | .compare => [.LUI .x11 514, .LUI .x12 515, .JAL .x1 924]
  | .savePivot =>
    [.LUI .x10 529, .SLLI .x11 .x19 12, .LUI .x15 448, .ADD .x11 .x11 .x15,
     .JAL .x1 708]
  | .saveCoefficient =>
    [.LUI .x10 530, .SLLI .x11 .x19 3, .ADD .x11 .x11 .x20, .SLLI .x11 .x11 12,
     .LUI .x15 320, .ADD .x11 .x11 .x15, .JAL .x1 680]
  | .pivotDivide => [.LUI .x10 512, .LUI .x11 534, .LUI .x12 529, .JAL .x1 1928]
  | .pivotCopy =>
    [.SLLI .x10 .x19 12, .LUI .x15 448, .ADD .x10 .x10 .x15,
     .LUI .x11 512, .JAL .x1 644]

def callEnd (block : CallBlock) (state : State) : State :=
  (callInstructions block).foldl execInstrBr state
def returnIndex (block : CallBlock) : Nat := callIndex block + (callInstructions block).length

theorem run_callSetup (block : CallBlock) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * callIndex block)) :
    Runs Program.image state (callEnd block state)
      (callInstructions block).length (callInstructions block).length := by
  apply run_path (callInstructions block)
    ((List.range (callInstructions block).length).map (callIndex block + ·)) state (by simp)
  · intro i; cases block <;> fin_cases i <;> rfl
  · intro i; cases block <;> fin_cases i <;>
      simp [callInstructions, callIndex, execInstrBr, pc_set, pc]
  · intro i; cases block <;> fin_cases i <;> simp [callInstructions, callIndex]
  · intro i; cases block <;> fin_cases i <;> rfl
  · intro i; cases block <;> fin_cases i <;> rfl

theorem callEnd_control (block : CallBlock) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * callIndex block)) :
    (callEnd block state).pc = BitVec.ofNat 64 (4096 + 4 * callTarget block) ∧
    (callEnd block state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * returnIndex block) := by
  cases block <;>
    simp [callEnd, callInstructions, callTarget, returnIndex, callIndex, execInstrBr,
      reg_pc, reg_set, pc_set, signExtend21, pc]

theorem callEnd_memory (block : CallBlock) (state : State) (address : Word) :
    (callEnd block state).getMem address = state.getMem address := by
  cases block <;> rfl

theorem callEnd_main (block : CallBlock) (state : State) :
    MainPreserved state (callEnd block state) := by
  intro reg saved
  cases block <;>
    simp only [callEnd, callInstructions, List.foldl_cons, List.foldl_nil,
      execInstrBr, reg_pc, reg_set]
  all_goals rcases saved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem callEnd_effect (block : CallBlock) (state : State) :
    WorkEffect state (callEnd block state) [] :=
  WorkEffect.of_memory (callEnd_main block state) (callEnd_memory block state)

theorem determinant_calc (k : Nat) :
    (BitVec.ofNat 64 k <<< 12) + 1835008#64 = workSlot (192+k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 k * BitVec.ofNat 64 4096 + BitVec.ofNat 64 1835008 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold workSlot indexedSlot Program.basisBase
  congr 1
  ring

theorem coefficient_calc (k j : Nat) :
    (((BitVec.ofNat 64 k <<< 3) + BitVec.ofNat 64 j) <<< 12) + 1310720#64 =
      workSlot (64 + 8*k+j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (BitVec.ofNat 64 k * BitVec.ofNat 64 8 + BitVec.ofNat 64 j) *
    BitVec.ofNat 64 4096 + BitVec.ofNat 64 1310720 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold workSlot indexedSlot Program.basisBase
  congr 1
  ring

theorem coefficient_calc_flat (k j : Nat) :
    (BitVec.ofNat 64 k <<< 15) + (BitVec.ofNat 64 j <<< 12) + 1310720#64 =
      workSlot (64 + 8*k+j) := by
  simpa using coefficient_calc k j

def destination (block : CallBlock) (k : Nat) : Nat :=
  match block with
  | .adjacent | .pivotSquare | .pivotDivide => 256
  | .coefficientSquare => 257 | .sum => 278 | .timesDeltaDenominator => 258 | .timesDeltaNumerator => 259
  | .savePivot => 273 | .saveCoefficient => 274 | .pivotCopy => 192+k | .compare => 0
def leftIndex (block : CallBlock) (k : Nat) : Nat :=
  match block with
  | .adjacent => 192+(k+1) | .coefficientSquare | .saveCoefficient => 64+8*k+(k-1)
  | .sum | .timesDeltaNumerator | .pivotCopy => 256 | .timesDeltaDenominator | .pivotDivide => 278
  | .pivotSquare | .savePivot => 192+k | .compare => 258
def rightIndex (block : CallBlock) (k : Nat) : Nat :=
  match block with
  | .adjacent => 192+(k-1) | .coefficientSquare => 64+8*k+(k-1)
  | .sum => 257 | .timesDeltaDenominator => 285 | .pivotSquare => 192+k | .timesDeltaNumerator => 284
  | .compare => 259 | .pivotDivide => 273 | .savePivot | .saveCoefficient | .pivotCopy => 0

theorem callEnd_arguments (block : CallBlock) (state : State) (k : Nat)
    (index : state.getReg .x19 = BitVec.ofNat 64 k)
    (previous : state.getReg .x20 = BitVec.ofNat 64 (k-1))
    (next : state.getReg .x24 = BitVec.ofNat 64 (k+1)) :
    (block ≠ .compare → (callEnd block state).getReg .x10 = workSlot (destination block k)) ∧
    (callEnd block state).getReg .x11 = workSlot (leftIndex block k) ∧
    (block ≠ .savePivot → block ≠ .saveCoefficient → block ≠ .pivotCopy →
      (callEnd block state).getReg .x12 = workSlot (rightIndex block k)) := by
  cases block <;>
    simp [callEnd, callInstructions, destination, leftIndex, rightIndex, execInstrBr,
      reg_pc, reg_set, index, previous, next, determinant_calc, coefficient_calc]
  all_goals simp [coefficient_calc_flat, workSlot, indexedSlot, Program.basisBase]

end HermiteSVP.RiscvCandidate.MainLovasz
