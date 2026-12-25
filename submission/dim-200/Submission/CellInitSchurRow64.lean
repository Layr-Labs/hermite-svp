import Submission.CellInitSchurColumns64

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellCallChain64 CellInitializerSafety64 CellOperand64Values CellIo64.Loops

def schurRowStepLimit : Nat := 5+schurColumnStepLimit 1024
def schurRowCycleLimit : Nat := 5+schurColumnCycleLimit 1024

theorem schurRow_at (regions : Option MemoryRegions) (s : State) (heap i : Nat)
    (row : i<1024) (pc : s.pc=ControlLoop64.pcAt 557)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap) (safe : AllSafe (schurRowPrefix i (i+1)) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 931 ∧ Realizes t heap (CellPlan64.executeCalls (schurRowPrefix i (i+1)) values) ∧
      Persistent s t heap [9,5,8] ∧ steps ≤ schurRowStepLimit ∧ cycles ≤ schurRowCycleLimit := by
  have bounded := CellControlAssign64.complete_at ⟨9,by decide⟩ (.control ⟨6,by decide⟩ 1#12)
    CellImage64.image regions 557 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl))
    s pc base values realizes space access
  have aBase := (bounded.persistent.registers .x29 (Or.inl rfl)).trans base
  have boundValue := bounded.assigned.trans (control_one ⟨6,by decide⟩ s heap i base storedI)
  have cleared := CellControlAssign64.complete_at ⟨5,by decide⟩ (.literal 0#12) CellImage64.image regions
    560 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) _ bounded.pc aBase values bounded.realizes space access
  have before : Persistent s _ heap [9,5,8] :=
    (bounded.persistent.weaken (by intro slot member;simp_all)).trans
      (cleared.persistent.weaken (by intro slot member;simp_all))
  obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
    schurColumns_at regions _ heap i row cleared.pc
      ((before.registers .x29 (Or.inl rfl)).trans base)
      ((cleared.persistent.controls 9 (by decide) (by decide)).trans boundValue)
      ((before.controls 6 (by decide) (by decide)).trans storedI) cleared.assigned
      values cleared.realizes space access safe
  refine ⟨t,5+steps,5+cycles,(bounded.execution.trans cleared.execution).trans execution,finalPC,finalValues,
    before.trans (frame.weaken (by intro slot member;simp_all)),?_,?_⟩
  · have monotone := Nat.mul_le_mul_right (schurCellStepLimit+7) (show i+1≤1024+1 by omega)
    unfold schurRowStepLimit schurColumnStepLimit at *
    omega
  · have monotone := Nat.mul_le_mul_right (schurCellCycleLimit+7) (show i+1≤1024+1 by omega)
    unfold schurRowCycleLimit schurColumnCycleLimit at *
    omega

end HermiteSVP.Lll.CellInitExecution64
