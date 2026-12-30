import Submission.Digit32FloorEntryBase

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.Digit32FloorEntry.Scan
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution Digit32

def branch (s : State) : State := execInstrBr s (.BGEU .x3 .x4 16)
def bodyBlock : List Instr := [.SLLI .x3 .x3 1,.ADDI .x10 .x10 1]
def body (s : State) : State := runBlock bodyBlock (branch s)
def round (s : State) : State := jump (body s) 2097140#21
def state : Nat → State → State
  | 0,s => branch s
  | count+1,s => state count (round s)

theorem branch_data (s : State) : MachineData.DataEq (branch s) s := bgeu_data s .x3 .x4 16

theorem body_memory (s : State) : (body s).mem=s.mem := (branch_data s).mem

theorem body_register (s : State) (r : Reg) (apart : r≠.x3 ∧ r≠.x10) :
    (body s).getReg r=s.getReg r := by
  have same : (runBlock bodyBlock (branch s)).getReg r=(branch s).getReg r := by
    cases r <;> simp_all [bodyBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
  exact same.trans ((branch_data s).getReg r)

theorem round_memory (s : State) : (round s).mem=s.mem :=
  (jump_memory (body s) _).trans (body_memory s)

theorem round_register (s : State) (r : Reg) (apart : r≠.x3 ∧ r≠.x10) :
    (round s).getReg r=s.getReg r :=
  (jump_register (body s) _ r).trans (body_register s r apart)

theorem round_digit (s : State) : (round s).getReg .x3=s.getReg .x3 <<< 1 := by
  rw [round,jump_register]
  have effect : (body s).getReg .x3=(branch s).getReg .x3 <<< 1 := rfl
  exact effect.trans (congrArg (fun w : Word => w <<< 1) ((branch_data s).getReg .x3))

theorem round_count (s : State) : (round s).getReg .x10=s.getReg .x10+1 := by
  rw [round,jump_register]
  have effect : (body s).getReg .x10=(branch s).getReg .x10+1 := rfl
  exact effect.trans (congrArg (fun w : Word => w+1) ((branch_data s).getReg .x10))

theorem state_memory (count : Nat) (s : State) : (state count s).mem=s.mem := by
  induction count generalizing s with
  | zero => exact (branch_data s).mem
  | succ count ih => exact (ih (round s)).trans (round_memory s)

theorem state_register (count : Nat) (s : State) (r : Reg) (apart : r≠.x3 ∧ r≠.x10) :
    (state count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => exact (branch_data s).getReg r
  | succ count ih => exact (ih (round s)).trans (round_register s r apart)

theorem branch_pc (s : State) : (branch s).pc=
    if (s.getReg .x3).toNat<(s.getReg .x4).toNat then s.pc+4 else s.pc+16 := by
  simp only [branch,execInstrBr,BitVec.ult_eq_decide,decide_eq_true_eq]
  by_cases h : (s.getReg .x3).toNat<(s.getReg .x4).toNat <;> simp only [h,not_true_eq_false,not_false_eq_true,ite_true,ite_false] <;> rfl

theorem round_pc (s : State) (more : (s.getReg .x3).toNat<(s.getReg .x4).toNat) :
    (round s).pc=s.pc := by
  have bodyPc : (body s).pc=(branch s).pc+8 :=
    block_pc bodyBlock (SignedControl.advances_of_all _ (by rfl)) _
  change (body s).pc+signExtend21 2097140#21=s.pc
  rw [bodyPc,branch_pc,ite_eq_left more]
  change s.pc+4+8+18446744073709551604#64=s.pc
  bv_omega

theorem branch_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 55) : Cps whole regions s (branch s) 1 :=
  instruction_cps whole start bounded placed 55 (by decide) _ rfl rfl regions s pc
    (by cases regions <;> rfl) (by rfl)

theorem round_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 55) (more : (s.getReg .x3).toNat<(s.getReg .x4).toNat) :
    Cps whole regions s (round s) 4 := by
  have branchedPc : (branch s).pc=pcAt start 56 := by
    rw [branch_pc,ite_eq_left more,pc]
    exact pcAt_add start 55 1
  have safe : Safe whole regions bodyBlock (branch s) := by
    have first := FixedMemorySafety.pure_ok whole regions (branch s) (.SLLI .x3 .x3 1) rfl
    have second := FixedMemorySafety.pure_ok whole regions
      (execInstrBr (branch s) (.SLLI .x3 .x3 1)) (.ADDI .x10 .x10 1) rfl
    exact ⟨first.1,first.2,second.1,second.2,True.intro⟩
  have moved := block_cps whole start bounded placed 56 bodyBlock (by decide)
    (by intro j hj;change j<2 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions (branch s) branchedPc safe
  have movedPc : (body s).pc=pcAt start 58 :=
    block_index bodyBlock (SignedControl.advances_of_all _ (by rfl)) _ start 56 branchedPc
  have jumped := instruction_cps whole start bounded placed 58 (by decide) (.JAL .x0 2097140#21)
    rfl rfl regions (body s) movedPc (by cases regions <;> rfl) (by rfl)
  exact ((branch_cps whole start bounded placed regions s pc).trans moved).trans jumped

theorem below_normalized (top i : Nat) (positive : 0<top) (digit : top<base)
    (before : i<normalizationShift top) : top*2^i<base/2 := by
  have logSmall : top.log2<32 := (Nat.log2_lt (by omega)).mpr digit
  have upper : top<2^(top.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  have exponent : top.log2+1+i≤31 := by unfold normalizationShift at before;omega
  have result := Nat.mul_lt_mul_of_pos_right upper (pow_pos (by decide : 0<2) i)
  rw [← pow_add] at result
  have monotone := Nat.pow_le_pow_right (show 1≤2 by decide) exponent
  exact lt_of_lt_of_le result monotone

theorem scaled_small (top i : Nat) (positive : 0<top) (digit : top<base)
    (inside : i≤normalizationShift top) : top*2^i<base := by
  have bound := (normalizationShift_spec top positive digit).2.2
  exact lt_of_le_of_lt (Nat.mul_le_mul_left top (Nat.pow_le_pow_right (by decide) inside)) bound

structure Progress (s : State) (top i : Nat) : Prop where
  digit : s.getReg .x3=BitVec.ofNat 64 (top*2^i)
  threshold : s.getReg .x4=BitVec.ofNat 64 (base/2)
  count : s.getReg .x10=BitVec.ofNat 64 i

theorem Progress.values {s : State} {top i : Nat} (progress : Progress s top i)
    (positive : 0<top) (digit : top<base) (inside : i≤normalizationShift top) :
    (s.getReg .x3).toNat=top*2^i ∧ (s.getReg .x4).toNat=base/2 := by
  rw [progress.digit,progress.threshold,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans (scaled_small top i positive digit inside) (by decide : base<2^64)),
    Nat.mod_eq_of_lt (by decide : base/2<2^64)]
  exact ⟨rfl,rfl⟩

theorem Progress.next {s : State} {top i : Nat} (progress : Progress s top i) :
    Progress (round s) top (i+1) := by
  constructor
  · rw [round_digit,progress.digit,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (top*2^i)*BitVec.ofNat 64 2=BitVec.ofNat 64 (top*2^(i+1))
    rw [← BitVec.ofNat_mul,pow_succ,Nat.mul_assoc]
  · rw [round_register s .x4 (by decide)];exact progress.threshold
  · rw [round_count,progress.count,BitVec.ofNat_add]
    rfl

theorem run (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (top i remaining : Nat) (positive : 0<top) (digit : top<base)
    (complete : i+remaining=normalizationShift top) (progress : Progress s top i)
    (pc : s.pc=pcAt start 55) :
    Cps whole regions s (state remaining s) (4*remaining+1) ∧
    (state remaining s).pc=pcAt start 59 ∧
    (state remaining s).getReg .x10=BitVec.ofNat 64 (normalizationShift top) := by
  induction remaining generalizing s i with
  | zero =>
    have index : i=normalizationShift top := by omega
    have values := progress.values positive digit (by omega)
    have ready : ¬(s.getReg .x3).toNat<(s.getReg .x4).toNat := by
      rw [values.1,values.2,index]
      exact Nat.not_lt.mpr (normalizationShift_spec top positive digit).2.1
    refine ⟨branch_cps whole start bounded placed regions s pc,?_,?_⟩
    · change (branch s).pc=_
      rw [branch_pc,ite_eq_right ready,pc]
      exact pcAt_add start 55 4
    · exact ((branch_data s).getReg .x10).trans (progress.count.trans (congrArg (BitVec.ofNat 64) index))
  | succ remaining ih =>
    have values := progress.values positive digit (by omega)
    have more : (s.getReg .x3).toNat<(s.getReg .x4).toNat := by
      rw [values.1,values.2]
      exact below_normalized top i positive digit (by omega)
    have tail := ih (round s) (i+1) (by omega) progress.next ((round_pc s more).trans pc)
    refine ⟨?_,tail.2⟩
    simpa only [state,show 4*(remaining+1)+1=4+(4*remaining+1) by omega] using
      (round_cps whole start bounded placed regions s pc more).trans tail.1

end HermiteSVP.Lll.Digit32FloorEntry.Scan
