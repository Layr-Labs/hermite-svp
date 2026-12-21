import Submission.CellStartup64Entry
import Submission.CellMachinePrepare64
import Submission.CellImage64Leaves

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellStartup64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops CellMachineCall64

def constantCell (i : Fin 4) : Cell := ⟨.constant,i.val⟩
def constantOperand (i : Fin 4) : Operand := ⟨.constant,.scalar (.literal (BitVec.ofNat 12 i.val))⟩
/-- The Lovasz comparison uses 50 times the doubled left-hand side and 99 times
the squared determinant. Both coefficients fit a single magnitude digit. -/
def constantAt (i : Nat) : Nat := if i=2 then 500 else if i=3 then 999 else i
def constantValue (i : Fin 4) : Nat := constantAt i.val
def constantCall (i : Fin 4) : Call := .small (constantOperand i) (constantValue i)
def constantOffset (i : Fin 4) : BitVec 21 := BitVec.ofNat 21 (11100-56*i.val)
def constantStart (i : Fin 4) : Nat := 237+14*i.val
def constantState (i : Fin 4) (s : State) : State :=
  CallExecution.returnState (CellSetSmall64.state (CallExecution.callState (constantOffset i) ((constantCall i).prepared s)))

theorem constant_operand (i : Fin 4) (s : State) : (constantOperand i).cell s=constantCell i := by
  fin_cases i <;> rfl
theorem constant_placed (i : Fin 4) : (constantCell i).placed := i.isLt
theorem constant_steps (i : Fin 4) : (constantCall i).steps=13 := rfl
theorem constant_cycles (i : Fin 4) : (constantCall i).cycles=14 := rfl
theorem constant_setup (i : Fin 4) : ∀j (hj : j<(constantCall i).steps),
    (CellImage64.image.code[constantStart i+j]?).bind decodeInstruction=some (.base (constantCall i).block[j]) := by
  fin_cases i <;> exact CellImage64.decoded_slice CellImage64.image _ _ (by rfl)
theorem constant_jal (i : Fin 4) :
    (CellImage64.image.code[constantStart i+13]?).bind decodeInstruction=some (.base (.JAL .x1 (constantOffset i))) := by
  fin_cases i <;> rfl
theorem constant_lands (i : Fin 4) : pcAt (constantStart i+13)+signExtend21 (constantOffset i)=pcAt 3025 := by
  fin_cases i <;> rfl

theorem constant_at (regions : Option MemoryRegions) (i : Fin 4) (s : State) (heap : Nat) (values : Heap)
    (realizes : Realizes s heap values) (pc : s.pc=pcAt (constantStart i))
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellCall64.Result CellImage64.image regions (constantStart i+13) heap s (constantState i s)
      (CellHeap64.assign values (constantCell i) (constantValue i)) 19 20 := by
  have front := (constantCall i).prepare_at CellImage64.image regions (constantStart i) heap
    (by have small:=i.isLt;rw [constant_steps];unfold constantStart;omega) (constant_setup i) s pc base ports
  have pointer := (constantCall i).prepared_output s heap base
  change ((constantCall i).prepared s).getReg .x20=((constantOperand i).cell s).pointer heap at pointer
  rw [constant_operand] at pointer
  have bound : constantValue i≤999 := by fin_cases i <;> decide
  have smallValue : ((constantCall i).prepared s).getReg .x10=BitVec.ofNat 64 (constantValue i) := by
    fin_cases i <;> rfl
  have valueNat : (((constantCall i).prepared s).getReg .x10).toNat=constantValue i := by
    rw [smallValue,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have small : Digit32.Digit (((constantCall i).prepared s).getReg .x10) := by
    unfold Digit32.Digit
    rw [valueNat]
    unfold Digit32.base
    omega
  have body := CellInvoke64.set_small CellImage64.image regions (constantStart i+13) 3025 heap
    (by have h:=i.isLt;unfold constantStart;omega) (by decide) (constantOffset i) (constant_jal i)
    CellImage64.cell_set_small_return CellImage64.cell_set_small_placed ((constantCall i).prepared s)
    ((constantCall i).prepared_pc s (constantStart i) pc) (constant_lands i) values
    ((constantCall i).prepared_realizes realizes) space ports (constantCell i) (constant_placed i) pointer small
  rw [valueNat] at body
  exact (constantCall i).complete_prepared CellImage64.image regions (constantStart i+13) heap s (constantState i s)
    _ 6 6 front body

theorem small_call_external (offset : BitVec 21) (s : State) (heap : Nat) (cell : Cell)
    (placed : cell.placed) (pointer : s.getReg .x20=cell.pointer heap) (space : heap+scratchBytes≤2^64) :
    ExternalFrame s (CallExecution.returnState (CellSetSmall64.state (CallExecution.callState offset s))) heap := by
  intro address outside
  have digit := external_cell heap address outside space cell placed 2 (by have h:=CellPorts64.capacity_positive cell.kind;omega)
  have len := external_cell heap address outside space cell placed 0 (by omega)
  have sign := external_cell heap address outside space cell placed 1 (by omega)
  have first : cell.wordAddress heap 2=cell.pointer heap := by
    have h := cell.word_digit heap 0
    simpa only [Digit32MemorySplice.atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero,Nat.zero_add] using h.symm
  rw [first] at digit
  rw [length_address] at len
  rw [sign_address] at sign
  apply CallExecution.call_frame
  apply CellSetSmall64.state_frame
  · change address≠s.getReg .x20
    rw [pointer];exact digit
  · change address≠s.getReg .x20-8
    rw [pointer];exact sign
  · change address≠s.getReg .x20-16
    rw [pointer];exact len

theorem constant_external (i : Fin 4) (s : State) (heap : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64) :
    ExternalFrame s (constantState i s) heap := by
  have pointer := (constantCall i).prepared_output s heap base
  change ((constantCall i).prepared s).getReg .x20=((constantOperand i).cell s).pointer heap at pointer
  rw [constant_operand] at pointer
  exact (ExternalFrame.of_memory ((constantCall i).prepared_memory s) heap).trans
    (small_call_external (constantOffset i) ((constantCall i).prepared s) heap (constantCell i) (constant_placed i) pointer space)

def constantsState (s : State) : State := constantState 3 (constantState 2 (constantState 1 (constantState 0 s)))
def constantsValues (values : Heap) : Heap :=
  CellHeap64.assign (CellHeap64.assign (CellHeap64.assign (CellHeap64.assign values (constantCell 0) 0) (constantCell 1) 1) (constantCell 2) 500) (constantCell 3) 999

theorem constants_at (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (realizes : Realizes s heap values) (pc : s.pc=pcAt 237)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    CellCall64.Result CellImage64.image regions 292 heap s (constantsState s) (constantsValues values) 76 80 := by
  have c0 := constant_at regions 0 s heap values realizes pc base space ports
  have c1 := constant_at regions 1 _ heap _ c0.realizes c0.pc ((c0.registers .x29 (Or.inl rfl)).trans base) space ports
  have c2 := constant_at regions 2 _ heap _ c1.realizes c1.pc
    ((c1.registers .x29 (Or.inl rfl)).trans ((c0.registers .x29 (Or.inl rfl)).trans base)) space ports
  have c3 := constant_at regions 3 _ heap _ c2.realizes c2.pc
    ((c2.registers .x29 (Or.inl rfl)).trans ((c1.registers .x29 (Or.inl rfl)).trans ((c0.registers .x29 (Or.inl rfl)).trans base))) space ports
  refine ⟨Cps.trans (Cps.trans (Cps.trans c0.execution c1.execution) c2.execution) c3.execution,c3.pc,c3.realizes,
    ((c0.controls.trans c1.controls).trans c2.controls).trans c3.controls,?_⟩
  intro r kept
  exact (c3.registers r kept).trans ((c2.registers r kept).trans ((c1.registers r kept).trans (c0.registers r kept)))

theorem constants_external (regions : Option MemoryRegions) (s : State) (heap : Nat) (values : Heap)
    (realizes : Realizes s heap values) (pc : s.pc=pcAt 237)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) : ExternalFrame s (constantsState s) heap := by
  have c0 := constant_at regions 0 s heap values realizes pc base space ports
  have b1 := (c0.registers .x29 (Or.inl rfl)).trans base
  have c1 := constant_at regions 1 _ heap _ c0.realizes c0.pc b1 space ports
  have b2 := (c1.registers .x29 (Or.inl rfl)).trans b1
  have c2 := constant_at regions 2 _ heap _ c1.realizes c1.pc b2 space ports
  have b3 := (c2.registers .x29 (Or.inl rfl)).trans b2
  intro address outside
  exact (constant_external 3 _ heap b3 space address outside).trans
    ((constant_external 2 _ heap b2 space address outside).trans
      ((constant_external 1 _ heap b1 space address outside).trans (constant_external 0 s heap base space address outside)))

theorem constants_values (values : Heap) (cell : Cell) :
    constantsValues values cell=if cell.kind=.constant ∧ cell.index<4 then (constantAt cell.index : Int) else values cell := by
  rcases cell with ⟨kind,index⟩
  cases kind <;> simp [constantsValues,CellHeap64.assign,constantCell,constantAt]
  split_ifs <;> omega

end HermiteSVP.Lll.CellStartup64
