import Submission.CellMachineCall64
import Submission.CellSafetyInput64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellMachineCall64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64

/-- A state-independent ceiling. More precise semantic widths may replace it
when composing the main controller's weighted work bound. -/
def Call.maxLeafBudget : Call → Nat
  | .small _ _ => 6
  | .copy _ source => 6*source.kind.capacity+8
  | .mul _ left right => 14*left.kind.capacity*right.kind.capacity+21*left.kind.capacity+11*right.kind.capacity+18
  | .add _ left right | .sub _ left right => 26*max left.kind.capacity right.kind.capacity+82
  | .floor _ left right => 19*left.kind.capacity+16*right.kind.capacity+(left.kind.capacity+1)*(30*right.kind.capacity+87)+227
  | .abs _ => 1

theorem Operand.length_bound (operand : Operand) {s : State} {heap : Nat} {values : Heap}
    (realizes : Realizes s heap values) (placed : (operand.cell s).placed) :
    operand.length s heap≤operand.kind.capacity := (realizes (operand.cell s) placed).1.fits

theorem Call.leafBudget_bound (call : Call) (s : State) (heap : Nat) (values : Heap)
    (realizes : Realizes s heap values) (input : call.Input s heap values) :
    call.leafBudget s heap≤call.maxLeafBudget := by
  cases call with
  | small target value | abs target => exact Nat.le_refl _
  | copy target source =>
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (source.length_bound realizes input.fits.1)) 8
  | mul target left right =>
    have leftBound := left.length_bound realizes input.fits.1
    have rightBound := right.length_bound realizes input.fits.2.1
    dsimp only [Call.leafBudget,Call.maxLeafBudget]
    gcongr
  | add target left right | sub target left right =>
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 26
      (max_le_max (left.length_bound realizes input.fits.1) (right.length_bound realizes input.fits.2.1))) 82
  | floor target left right =>
    have leftBound := left.length_bound realizes input.fits.1
    have rightBound := right.length_bound realizes input.fits.2.1
    have widthBound : left.length s heap-right.length s heap+1≤left.kind.capacity+1 := by omega
    have perDigitBound : 30*right.length s heap+87≤30*right.kind.capacity+87 := by omega
    have product := Nat.mul_le_mul widthBound perDigitBound
    dsimp only [Call.leafBudget,Call.maxLeafBudget,Digit32Floor.budget]
    omega

theorem call_at_bounded (call : Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (site : call.Site whole start) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (input : call.Input s heap values) :
    ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
      (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
      steps≤call.steps+call.maxLeafBudget ∧ cycles≤call.cycles+call.maxLeafBudget := by
  obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ := call_at call whole regions start heap site s pc base values realizes space ports input
  have bound := call.leafBudget_bound s heap values realizes input
  exact ⟨t,steps,cycles,result,stepBound.trans (Nat.add_le_add_left bound _),cycleBound.trans (Nat.add_le_add_left bound _)⟩

def Call.effMaxLeafBudget : Call → Nat
  | .small _ _ => 6
  | .copy _ source => 6*CellSafety64.effCap source.kind+8
  | .mul _ left right => 14*CellSafety64.effCap left.kind*CellSafety64.effCap right.kind+21*CellSafety64.effCap left.kind+11*CellSafety64.effCap right.kind+18
  | .add _ left right | .sub _ left right => 26*max (CellSafety64.effCap left.kind) (CellSafety64.effCap right.kind)+82
  | .floor _ left right => 19*CellSafety64.effCap left.kind+16*CellSafety64.effCap right.kind+(CellSafety64.effCap left.kind+1)*(30*CellSafety64.effCap right.kind+87)+227
  | .abs _ => 1

theorem Call.effLeafBudget_bound (call : Call) (s : State) (heap : Nat) (values : Heap)
    (realizes : Realizes s heap values) (safe : CellSafety64.CallSafeEff (call.concrete s) values) :
    call.leafBudget s heap ≤ call.effMaxLeafBudget := by
  cases call with
  | small target value | abs target => exact Nat.le_refl _
  | copy target source =>
    have srcBound : source.length s heap ≤ CellSafety64.effCap source.kind :=
      CellSafetyInput64.length_le realizes (source.cell s) safe.fits.1 _
        (safe.fits.2.mono (Nat.min_le_left _ _))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 srcBound) 8
  | mul target left right =>
    obtain ⟨lp, rp, _, _, m, n, dm, dn, hm, hn, _⟩ := safe.fits
    have leftBound : left.length s heap ≤ CellSafety64.effCap left.kind :=
      (CellSafetyInput64.length_le realizes (left.cell s) lp m dm).trans hm
    have rightBound : right.length s heap ≤ CellSafety64.effCap right.kind :=
      (CellSafetyInput64.length_le realizes (right.cell s) rp n dn).trans hn
    dsimp only [Call.leafBudget, Call.effMaxLeafBudget]
    gcongr
  | add target left right | sub target left right =>
    obtain ⟨lp, rp, _, _, m, n, dm, dn, hm, hn, _⟩ := safe.fits
    have leftBound : left.length s heap ≤ CellSafety64.effCap left.kind :=
      (CellSafetyInput64.length_le realizes (left.cell s) lp m dm).trans hm
    have rightBound : right.length s heap ≤ CellSafety64.effCap right.kind :=
      (CellSafetyInput64.length_le realizes (right.cell s) rp n dn).trans hn
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 26 (max_le_max leftBound rightBound)) 82
  | floor target left right =>
    obtain ⟨lp, rp, _, _, dl, dr, _⟩ := safe.fits
    have leftBound : left.length s heap ≤ CellSafety64.effCap left.kind :=
      CellSafetyInput64.length_le realizes (left.cell s) lp _ (dl.mono (Nat.min_le_left _ _))
    have rightBound : right.length s heap ≤ CellSafety64.effCap right.kind :=
      CellSafetyInput64.length_le realizes (right.cell s) rp _ dr
    have widthBound : left.length s heap - right.length s heap + 1 ≤ CellSafety64.effCap left.kind + 1 := by omega
    have perDigitBound : 30*right.length s heap + 87 ≤ 30*CellSafety64.effCap right.kind + 87 := by omega
    have product := Nat.mul_le_mul widthBound perDigitBound
    dsimp only [Call.leafBudget, Call.effMaxLeafBudget, Digit32Floor.budget]
    omega

theorem call_at_eff (call : Call) (whole : Image) (regions : Option MemoryRegions) (start heap : Nat)
    (site : call.Site whole start) (s : State) (pc : s.pc=ControlLoop64.pcAt start)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (values : Heap) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (safe : CellSafety64.CallSafeEff (call.concrete s) values) :
    ∃t steps cycles,CellCall64.Result whole regions (start+call.steps) heap s t
      (CellPlan64.executeCall values (call.concrete s)) steps cycles ∧
      steps≤call.steps+call.effMaxLeafBudget ∧ cycles≤call.cycles+call.effMaxLeafBudget := by
  have input := CellSafetyInput64.input call s heap values realizes safe.toCallSafe
  obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ := call_at call whole regions start heap site s pc base values realizes space ports input
  have bound := call.effLeafBudget_bound s heap values realizes safe
  exact ⟨t,steps,cycles,result,stepBound.trans (Nat.add_le_add_left bound _),cycleBound.trans (Nat.add_le_add_left bound _)⟩

end HermiteSVP.Lll.CellMachineCall64
