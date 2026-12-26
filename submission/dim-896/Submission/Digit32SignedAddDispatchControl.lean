import Submission.Digit32SignedAddDispatchTypes

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbArithmetic

inductive Branch where
  | sign | addOrder | firstLength | secondLength | digitOrder
  deriving DecidableEq
def branchInstr : Branch → Instr
  | .sign => .BNE .x28 .x14 164
  | .addOrder => .BGEU .x12 .x13 28
  | .firstLength => .BLTU .x12 .x13 72
  | .secondLength => .BLTU .x13 .x12 96
  | .digitOrder => .BGEU .x2 .x3 32
def branchIndex : Branch → Nat
  | .sign => 9 | .addOrder => 10 | .firstLength => 50 | .secondLength => 51 | .digitOrder => 67
def branchTarget : Branch → Nat
  | .sign => 50 | .addOrder => 17 | .firstLength => 68 | .secondLength => 75 | .digitOrder => 75
def branchTaken (kind : Branch) (s : State) : Prop := match kind with
  | .sign => s.getReg .x28 ≠ s.getReg .x14
  | .addOrder => (s.getReg .x13).toNat ≤ (s.getReg .x12).toNat
  | .firstLength => (s.getReg .x12).toNat < (s.getReg .x13).toNat
  | .secondLength => (s.getReg .x13).toNat < (s.getReg .x12).toNat
  | .digitOrder => (s.getReg .x3).toNat ≤ (s.getReg .x2).toNat
instance (kind : Branch) (s : State) : Decidable (branchTaken kind s) := by
  cases kind <;> unfold branchTaken <;> infer_instance
def branchState (kind : Branch) (s : State) : State := execInstrBr s (branchInstr kind)

theorem branch_memory (kind : Branch) (s : State) : (branchState kind s).mem=s.mem := by
  cases kind <;> simp only [branchState,branchInstr,execInstrBr] <;> split <;> rfl
theorem branch_register (kind : Branch) (s : State) (r : Reg) : (branchState kind s).getReg r=s.getReg r := by
  cases kind <;> simp only [branchState,branchInstr,execInstrBr] <;> split <;> rfl
theorem branch_pc (kind : Branch) (s : State) (start : Nat) (pc : s.pc=pcAt start (branchIndex kind)) :
    (branchState kind s).pc=pcAt start (if branchTaken kind s then branchTarget kind else branchIndex kind+1) := by
  cases kind <;>
    simp only [branchState,branchInstr,execInstrBr,branchTaken,branchTarget,branchIndex,
      bne_iff_ne,BitVec.ult_eq_decide,decide_eq_true_eq,not_lt,MachineState.setPC] <;>
    split <;> simp_all only [ite_true,ite_false] <;>
    norm_num [branchIndex,pcAt,signExtend13] <;> bv_omega
theorem branch_cps (kind : Branch) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State)
    (pc : s.pc=pcAt start (branchIndex kind)) : Cps whole regions s (branchState kind s) 1 := by
  intro fuel
  have found : fetch whole s=some (.base (branchInstr kind)) :=
    fetch_of_code whole s (start+branchIndex kind) _
      (by cases kind <;> simp only [branchIndex] <;> omega) pc
      (by rw [placed (branchIndex kind) (by cases kind <;> decide)];cases kind <;> rfl)
  have h := ordinary_step whole s fuel regions (branchInstr kind) found
    (by cases kind <;> cases regions <;> rfl) (by cases kind <;> rfl)
  simpa only [Nat.add_comm,branchState,show instructionCycles (.base (branchInstr kind))=1 by cases kind <;> rfl] using h

def swapBlock : List Instr :=
  [.ADDI .x2 .x18 0,.ADDI .x18 .x19 0,.ADDI .x19 .x2 0,
   .ADDI .x2 .x12 0,.ADDI .x12 .x13 0,.ADDI .x13 .x2 0]
def swapped (s : State) : State := runBlock swapBlock s
def signSwapped (s : State) : State := execInstrBr (swapped s) (.ADDI .x28 .x14 0)
theorem swapped_memory (s : State) : (swapped s).mem=s.mem := rfl
theorem swapped_register (s : State) (r : Reg) (apart : r∉[.x2,.x18,.x19,.x12,.x13]) :
    (swapped s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem swapped_fields (s : State) :
    (swapped s).getReg .x18=s.getReg .x19 ∧ (swapped s).getReg .x19=s.getReg .x18 ∧
    (swapped s).getReg .x12=s.getReg .x13 ∧ (swapped s).getReg .x13=s.getReg .x12 := by
  simp [swapped,swapBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
theorem swapped_pc (s : State) : (swapped s).pc=s.pc+24 :=
  block_pc swapBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem signSwapped_memory (s : State) : (signSwapped s).mem=s.mem := rfl
theorem signSwapped_register (s : State) (r : Reg) (apart : r∉[.x2,.x18,.x19,.x12,.x13,.x28]) :
    (signSwapped s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem signSwapped_fields (s : State) :
    (signSwapped s).getReg .x18=s.getReg .x19 ∧ (signSwapped s).getReg .x19=s.getReg .x18 ∧
    (signSwapped s).getReg .x12=s.getReg .x13 ∧ (signSwapped s).getReg .x13=s.getReg .x12 ∧
    (signSwapped s).getReg .x28=s.getReg .x14 := by
  simp [signSwapped,swapped,swapBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
theorem signSwapped_pc (s : State) : (signSwapped s).pc=s.pc+28 := by
  change (swapped s).pc+4=_
  rw [swapped_pc,BitVec.add_assoc]
  rfl
theorem swapped_cps (difference : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State)
    (pc : s.pc=pcAt start (if difference then 68 else 11)) : Cps whole regions s (swapped s) 6 := by
  intro fuel
  exact registerBlock_at swapBlock (by simp [swapBlock,pureRegister])
    whole (start+(if difference then 68 else 11))
    (by cases difference <;> change _+6<2^40 <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega)
    (by
      intro i hi
      have small : i<6 := hi
      rw [show start+(if difference then 68 else 11)+i=start+((if difference then 68 else 11)+i) by omega,
        placed ((if difference then 68 else 11)+i) (by cases difference <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega)]
      cases difference <;> interval_cases i <;> rfl)
    s pc fuel regions
theorem signSwapped_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 68) :
    Cps whole regions s (signSwapped s) 7 := by
  apply Cps.trans (b:=1) (swapped_cps true whole regions start bounded placed s pc)
  intro fuel
  have here : (swapped s).pc=pcAt start 74 := by rw [swapped_pc,pc];unfold pcAt;bv_omega
  have h := ordinary_step whole (swapped s) fuel regions (.ADDI .x28 .x14 0)
    (fetch_of_code whole (swapped s) (start+74) _ (by omega) here (by rw [placed 74 (by decide)];rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,signSwapped,show instructionCycles (.base (.ADDI .x28 .x14 0))=1 from rfl] using h

def compareBlock : List Instr := [.ADDI .x5 .x12 (-1),.SLLI .x5 .x5 3,.ADD .x6 .x19 .x5,.ADD .x5 .x18 .x5]
def compareReady (s : State) : State := runBlock compareBlock s
theorem compareReady_memory (s : State) : (compareReady s).mem=s.mem := rfl
theorem compareReady_register (s : State) (r : Reg) (apart : r≠.x5 ∧ r≠.x6) :
    (compareReady s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem compareReady_pointers (s : State) :
    (compareReady s).getReg .x5=s.getReg .x18+((s.getReg .x12-1)<<<3) ∧
    (compareReady s).getReg .x6=s.getReg .x19+((s.getReg .x12-1)<<<3) := by
  have down : s.getReg .x12+signExtend12 (-1 : BitVec 12)=s.getReg .x12-1 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  constructor
  · change s.getReg .x18+((s.getReg .x12+signExtend12 (-1 : BitVec 12))<<<3)=_
    rw [down]
  · change s.getReg .x19+((s.getReg .x12+signExtend12 (-1 : BitVec 12))<<<3)=_
    rw [down]
theorem compareReady_pc (s : State) : (compareReady s).pc=s.pc+16 :=
  block_pc compareBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem compareReady_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 52) :
    Cps whole regions s (compareReady s) 4 := by
  intro fuel
  exact registerBlock_at compareBlock (by simp [compareBlock,pureRegister]) whole (start+52)
    (by change start+52+4<2^40;omega)
    (by intro i hi;have small : i<4 := hi;rw [show start+52+i=start+(52+i) by omega,placed (52+i) (by omega)];interval_cases i <;> rfl)
    s pc fuel regions

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch
