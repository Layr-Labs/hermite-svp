import Submission.CellMachinePrepare64

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellMachineCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic
open CellLayout64 CellHeap64 CellControl64 CellIndex64

structure Link (whole : Image) (caller start count entry : Nat) (offset : BitVec 21) : Prop where
  callerBound : caller<2^40
  bounded : start+count<2^40
  callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset))
  returnWord : (whole.code[start+count]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0))
  lands : ControlLoop64.pcAt caller+signExtend21 offset=ControlLoop64.pcAt (start+entry)

def Call.Code (call : Call) (whole : Image) (caller : Nat) : Prop := match call with
  | .small _ _ => ∃start offset,Link whole caller start 4 0 offset ∧
      ∀j<4,whole.code[start+j]?=CellSetSmall64.image.code[j]?
  | .copy _ _ => ∃start offset,Link whole caller start 12 0 offset ∧ Digit32CellCopy.Placed whole start
  | .mul _ _ _ => ∃start offset,Link whole caller start 53 0 offset ∧
      ∀j<53,whole.code[start+j]?=Digit32FullMultiply.image.code[j]?
  | .add _ _ _ => ∃start offset,Link whole caller start 121 (Digit32SignedAdd.Dispatch.entryIndex false) offset ∧
      Digit32SignedAdd.Placed whole start
  | .sub _ _ _ => ∃start offset,Link whole caller start 121 (Digit32SignedAdd.Dispatch.entryIndex true) offset ∧
      Digit32SignedAdd.Placed whole start
  | .floor _ _ _ => ∃start offset,Link whole caller start 251 0 offset ∧ Digit32FloorEntry.Placed whole start
  | .abs _ => caller+1<2^40 ∧ whole.code[caller]?=CellAbs64.image.code[0]?

structure Call.Site (call : Call) (whole : Image) (start : Nat) : Prop where
  bounded : start+call.steps<2^40
  setupCode : ∀i (hi : i<call.steps),
    (whole.code[start+i]?).bind decodeInstruction=some (.base call.block[i])
  leafCode : call.Code whole (start+call.steps)

def Operand.length (operand : Operand) (s : State) (heap : Nat) : Nat :=
  Digit32Cell.usedLength s ((operand.cell s).pointer heap)

def Call.Fits (call : Call) (s : State) (heap : Nat) (values : Heap) : Prop := match call with
  | .small _ value => value≤3
  | .copy target source => (source.cell s).placed ∧ source.length s heap≤target.kind.capacity
  | .mul target left right => (left.cell s).placed ∧ (right.cell s).placed ∧
      target.cell s≠left.cell s ∧ target.cell s≠right.cell s ∧ left.length s heap+right.length s heap≤target.kind.capacity
  | .add target left right | .sub target left right => (left.cell s).placed ∧ (right.cell s).placed ∧
      target.cell s≠left.cell s ∧ target.cell s≠right.cell s ∧ max (left.length s heap) (right.length s heap)+1≤target.kind.capacity
  | .floor target left right => (left.cell s).placed ∧ (right.cell s).placed ∧
      target.cell s≠left.cell s ∧ target.cell s≠right.cell s ∧ left.length s heap≤target.kind.capacity ∧ 0<values (right.cell s)
  | .abs _ => True

structure Call.Input (call : Call) (s : State) (heap : Nat) (values : Heap) : Prop where
  targetPlaced : (call.target.cell s).placed
  fits : call.Fits s heap values

def Call.leafBudget (call : Call) (s : State) (heap : Nat) : Nat := match call with
  | .small _ _ => 6
  | .copy _ source => 6*source.length s heap+8
  | .mul _ left right => 14*left.length s heap*right.length s heap+21*left.length s heap+11*right.length s heap+18
  | .add _ left right | .sub _ left right => 26*max (left.length s heap) (right.length s heap)+82
  | .floor _ left right => Digit32Floor.budget (left.length s heap) (right.length s heap)+2
  | .abs _ => 1

theorem call_at (call : Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (site : call.Site whole start) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (input : call.Input s heap values) :
    ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
      (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
      steps≤call.steps+call.leafBudget s heap ∧ cycles≤call.cycles+call.leafBudget s heap := by
  have beforeExecution := call.prepare_at whole regions start heap site.bounded site.setupCode s pc base ports
  have beforePC := call.prepared_pc s start pc
  have beforeValues := call.prepared_realizes realizes
  have output := call.prepared_output s heap base
  have finish (t : State) (steps cycles : Nat)
      (result : CellCall64.Result whole regions (start+call.steps) heap (call.prepared s) t
        (CellPlan64.executeCall values (call.concrete s)) steps cycles)
      (stepBound : steps≤call.leafBudget s heap) (cycleBound : cycles≤call.leafBudget s heap) :
      ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
        (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
        steps≤call.steps+call.leafBudget s heap ∧ cycles≤call.cycles+call.leafBudget s heap := by
    exact ⟨t,call.steps+steps,call.cycles+cycles,
      call.complete_prepared whole regions _ heap s t _ steps cycles beforeExecution result,
      Nat.add_le_add_left stepBound _,Nat.add_le_add_left cycleBound _⟩
  cases call with
  | small target value =>
    obtain ⟨callee,offset,link,placed⟩ := site.leafCode
    have small : value≤3 := input.fits
    have word := prepared_small target value small s
    have digit : Digit32.Digit (((Call.small target value).prepared s).getReg .x10) := by
      rw [word]
      interval_cases value <;> unfold Digit32.Digit Digit32.base <;> decide
    have result := CellInvoke64.set_small whole regions _ callee heap link.callerBound link.bounded offset
      link.callWord link.returnWord placed _ beforePC link.lands values beforeValues space ports
      (target.cell s) input.targetPlaced output digit
    have valueBound : value<2^64 := by omega
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt valueBound] at result
    exact finish _ 6 6 result (Nat.le_refl _) (Nat.le_refl _)
  | copy target source =>
    obtain ⟨callee,offset,link,placed⟩ := site.leafCode
    have sourcePointer := prepared_copy_source target source s heap base
    have result := CellInvoke64.copy whole regions _ callee heap link.callerBound link.bounded offset
      link.callWord link.returnWord placed _ beforePC link.lands values beforeValues space ports
      (source.cell s) (target.cell s) input.fits.1 input.targetPlaced sourcePointer output
      (source.length s heap) ((Call.copy target source).prepared_length s _) input.fits.2
    exact finish _ _ _ result (Nat.le_refl _) (Nat.le_refl _)
  | mul target left right =>
    obtain ⟨callee,offset,link,placed⟩ := site.leafCode
    have pointers := prepared_binary (.mul target left right) target left right (Or.inl rfl) s heap base
    have result := CellInvoke64.multiply whole regions _ callee heap link.callerBound link.bounded offset
      link.callWord link.returnWord placed _ beforePC link.lands values beforeValues space ports
      (left.cell s) (right.cell s) (target.cell s) input.fits.1 input.fits.2.1 input.targetPlaced
      input.fits.2.2.1 input.fits.2.2.2.1 pointers.1 pointers.2 output
      (left.length s heap) (right.length s heap) ((Call.mul target left right).prepared_length s _)
      ((Call.mul target left right).prepared_length s _) input.fits.2.2.2.2
    exact finish _ _ _ result.1 ((Nat.add_le_add_right (Digit32FullMultiply.steps_le_cycles _ _ _) 2).trans result.2) result.2
  | add target left right =>
    obtain ⟨callee,offset,link,placed⟩ := site.leafCode
    have pointers := prepared_binary (.add target left right) target left right (Or.inr (Or.inl rfl)) s heap base
    obtain ⟨t,steps,cycles,result,same,bound⟩ := CellInvoke64.signed_add_sub whole regions _ callee heap
      link.callerBound link.bounded offset false link.callWord link.returnWord placed _ beforePC link.lands
      values beforeValues space ports (left.cell s) (right.cell s) (target.cell s) input.fits.1 input.fits.2.1 input.targetPlaced
      input.fits.2.2.1 input.fits.2.2.2.1 pointers.1 pointers.2 output
      (left.length s heap) (right.length s heap) ((Call.add target left right).prepared_length s _)
      ((Call.add target left right).prepared_length s _) input.fits.2.2.2.2
    exact finish t steps cycles result (same ▸ bound) bound
  | sub target left right =>
    obtain ⟨callee,offset,link,placed⟩ := site.leafCode
    have pointers := prepared_binary (.sub target left right) target left right (Or.inr (Or.inr (Or.inl rfl))) s heap base
    obtain ⟨t,steps,cycles,result,same,bound⟩ := CellInvoke64.signed_add_sub whole regions _ callee heap
      link.callerBound link.bounded offset true link.callWord link.returnWord placed _ beforePC link.lands
      values beforeValues space ports (left.cell s) (right.cell s) (target.cell s) input.fits.1 input.fits.2.1 input.targetPlaced
      input.fits.2.2.1 input.fits.2.2.2.1 pointers.1 pointers.2 output
      (left.length s heap) (right.length s heap) ((Call.sub target left right).prepared_length s _)
      ((Call.sub target left right).prepared_length s _) input.fits.2.2.2.2
    exact finish t steps cycles result (same ▸ bound) bound
  | floor target left right =>
    obtain ⟨callee,offset,link,placed⟩ := site.leafCode
    have pointers := prepared_binary (.floor target left right) target left right (Or.inr (Or.inr (Or.inr rfl))) s heap base
    obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ := CellInvoke64.floor whole regions _ callee heap
      link.callerBound link.bounded offset link.callWord link.returnWord placed _ beforePC link.lands
      values beforeValues space ports (left.cell s) (right.cell s) (target.cell s) input.fits.1 input.fits.2.1 input.targetPlaced
      input.fits.2.2.1 input.fits.2.2.2.1 pointers.1 pointers.2 output (prepared_workspace target left right s heap base)
      (left.length s heap) (right.length s heap) ((Call.floor target left right).prepared_length s _)
      ((Call.floor target left right).prepared_length s _) input.fits.2.2.2.2.1 input.fits.2.2.2.2.2
    rw [Int.fdiv_eq_ediv_of_nonneg _ (le_of_lt input.fits.2.2.2.2.2)] at result
    exact finish t steps cycles result stepBound cycleBound
  | abs target =>
    have result := CellAbs64.complete_at whole regions _ heap site.leafCode.1 site.leafCode.2 _ beforePC
      values beforeValues space ports (target.cell s) input.targetPlaced output
    exact finish _ 1 1 ⟨result.execution,result.pc,result.realizes,result.controls,fun reg _ => result.registers reg⟩
      (Nat.le_refl _) (Nat.le_refl _)

end HermiteSVP.Lll.CellMachineCall64
