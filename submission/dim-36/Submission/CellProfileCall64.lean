import Submission.CellProfileCost64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellProfileCost64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64

def core (call : CellPlan64.Call) (widths : Widths) : Nat := match call with
  | .mul _ _ _ => 14*(widths.left*widths.right)
  | .floor _ _ _ => TargetBudget.divisionCore (widths.quotient+1) widths.right
  | _ => 0

def extra (call : CellPlan64.Call) (width : Nat) : Nat := match call with
  | .small _ _ => 6
  | .copy _ _ => TargetFullBudget.copyExtra width+2
  | .mul _ _ _ => TargetFullBudget.mulExtra width+2
  | .add _ _ _ | .sub _ _ _ => TargetFullBudget.addExtra width+2
  | .floor _ _ _ => TargetFullBudget.floorExtra width+2
  | .abs _ => 1

theorem budget_envelope (call : CellPlan64.Call) (widths : Widths) (width : Nat)
    (left : widths.left≤width) (right : widths.right≤width) :
    budget call widths≤core call widths+extra call width := by
  cases call with
  | small target value | abs target => exact Nat.le_refl _
  | copy target source =>
    have bound := TargetFullBudget.copy_cost widths.left width left
    simp only [budget,core,extra,Nat.zero_add]
    omega
  | mul target a b =>
    have bound := TargetFullBudget.multiply_cost widths.left widths.right width left right
    simp only [budget,core,extra]
    omega
  | add target a b | sub target a b =>
    have bound := TargetFullBudget.add_cost widths.left widths.right width left right
    simp only [budget,core,extra,Nat.zero_add]
    omega
  | floor target a b =>
    have linear : 19*widths.left+16*widths.right≤35*width := by omega
    have products := Nat.mul_le_mul_left (widths.quotient+1) (show 30*widths.right+87≤30*widths.right+100 by omega)
    simp only [budget,core,extra,TargetBudget.divisionCore,TargetFullBudget.floorExtra]
    omega

/-- The same concrete callable execution, with a semantic effective-width
callback replacing the physical capacity ceiling. -/
theorem call_at_profiled (call : CellMachineCall64.Call) (whole : Image) (regions : Option MemoryRegions)
    (start heap : Nat) (site : call.Site whole start) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (safe : CellSafety64.CallSafe (call.concrete s) values) (widths : Widths)
    (profile : Profile (call.concrete s) values widths) :
    ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
      (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
      steps≤call.steps+budget (call.concrete s) widths ∧ cycles≤call.cycles+budget (call.concrete s) widths := by
  obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ :=
    CellMachineCall64.call_at call whole regions start heap site s pc base values realizes space ports
      (CellSafetyInput64.input call s heap values realizes safe)
  have bound := leafBudget_profile call s heap values widths realizes safe profile
  exact ⟨t,steps,cycles,result,stepBound.trans (Nat.add_le_add_left bound _),cycleBound.trans (Nat.add_le_add_left bound _)⟩

end HermiteSVP.Lll.CellProfileCost64
