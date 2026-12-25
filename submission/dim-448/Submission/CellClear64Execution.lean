import Submission.CellClear64State

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellClear64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 StraightExecution

def Cps (whole : Image) (regions : Option MemoryRegions) (s t : State) (steps cycles : Nat) : Prop :=
  ∀fuel,execute whole (steps+fuel) s regions=(execute whole fuel t regions).charge cycles

theorem Cps.trans {whole : Image} {regions : Option MemoryRegions} {s t u : State} {a b c d : Nat}
    (first : Cps whole regions s t a c) (second : Cps whole regions t u b d) : Cps whole regions s u (a+b) (c+d) := by
  intro fuel
  rw [Nat.add_assoc,first,second,charge_add]

def pcAt (start : Nat) : Word := BitVec.ofNat 64 (4096+4*start)
def loopPC (start remaining : Nat) : Word := if remaining=0 then pcAt (start+17) else pcAt start

def BodyPlaced (whole : Image) (start : Nat) (kind : Kind) : Prop :=
  ∀j<17,whole.code[start+j]?=(image kind).code[j]?
def SetupPlaced (whole : Image) (start : Nat) (kind : Kind) : Prop :=
  ∀j<6,whole.code[start+j]?=(setupImage kind).code[j]?
def Access (whole : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop :=
  ∀cell : Cell,cell.placed → CellSetSmall64Safety.Access whole regions (cell.pointer heap)

theorem pcAt_add (start delta : Nat) : pcAt start+BitVec.ofNat 64 (4*delta)=pcAt (start+delta) := by
  rw [pcAt,← BitVec.ofNat_add]
  congr 1
  omega

theorem setup_at (kind : Kind) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+6<2^40) (placed : SetupPlaced whole start kind)
    (s : State) (pc : s.pc=pcAt start) : Cps whole regions s (setupState kind s) 6 6 := by
  intro fuel
  apply registerBlock_at (setup kind) (setup_pure kind) whole start bounded
  · intro j hj
    change j<6 at hj
    rw [placed j hj]
    cases kind <;> interval_cases j <;> rfl
  · exact pc

theorem written_pc (kind : Kind) (s : State) : (written kind s).pc=s.pc+60 := by
  rw [written,CellSetSmall64.state_pc,addressed,CellAddress64.state_pc,BitVec.add_assoc]
  rfl

private theorem branch_pc_general (s : State) (off : BitVec 13) :
    (execInstrBr s (.BLTU .x21 .x22 off)).pc=
      if (s.getReg .x21).ult (s.getReg .x22) then s.pc+signExtend13 off else s.pc+4 := by
  simp only [execInstrBr]
  split <;> rfl

theorem round_pc (kind : Kind) (s : State) (start index remaining : Nat)
    (counter : s.getReg .x21=BitVec.ofNat 64 index) (limit : s.getReg .x22=BitVec.ofNat 64 kind.count)
    (total : index+1+remaining=kind.count) (pc : s.pc=pcAt start) :
    (round kind s).pc=loopPC start remaining := by
  have next : (advanced kind s).getReg .x21=BitVec.ofNat 64 (index+1) := by
    have h := round_index kind s index counter
    simpa only [round,branch_register] using h
  have nextLimit : (advanced kind s).getReg .x22=BitVec.ofNat 64 kind.count :=
    (increment_register (written kind s) .x22 (by decide)).trans ((written_register kind s .x22 (by simp)).trans limit)
  have cap:=kind_count_bound kind
  have indexBound : index+1<2^64 := by omega
  have limitBound : kind.count<2^64 := by omega
  rw [round,branch,branch_pc_general,next,nextLimit,BitVec.ult_eq_decide,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt indexBound,Nat.mod_eq_of_lt limitBound]
  by_cases zero : remaining=0
  · have no : ¬index+1<kind.count := by omega
    simp only [no,decide_false,Bool.false_eq_true,ite_false]
    rw [advanced_pc,pc,loopPC,ite_eq_left zero,BitVec.add_assoc]
    exact pcAt_add start 17
  · have yes : index+1<kind.count := by omega
    simp only [yes,decide_true,ite_true]
    change (advanced kind s).pc+(-64 : Word)=loopPC start remaining
    rw [advanced_pc,pc,loopPC,ite_eq_right zero,BitVec.add_assoc,
      show (64 : Word)+(-64 : Word)=0#64 by decide,BitVec.add_zero]

theorem round_at (kind : Kind) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+17<2^40) (placed : BodyPlaced whole start kind)
    (s : State) (heap index : Nat) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (counter : s.getReg .x21=BitVec.ofNat 64 index) (inside : index<kind.count)
    (pc : s.pc=pcAt start) (access : Access whole regions heap) : Cps whole regions s (round kind s) 17 18 := by
  intro fuel
  have addressPC : (addressed kind s).pc=pcAt (start+11) := by
    rw [addressed,CellAddress64.state_pc,pc]
    exact pcAt_add start 11
  have writtenPC : (written kind s).pc=pcAt (start+15) := by rw [written_pc,pc];exact pcAt_add start 15
  have advancedPC : (advanced kind s).pc=pcAt (start+16) := by rw [advanced_pc,pc];exact pcAt_add start 16
  have addressRun := CellAddress64.run_at kind .destination whole start (by omega)
    (by
      intro j hj
      change j<11 at hj
      rw [placed j (by omega)]
      cases kind <;> interval_cases j <;> rfl)
    s pc (4+(1+(1+fuel))) regions
  have writeRun := CellSetSmall64.run_at whole (start+11) (by omega)
    (by intro j hj;rw [Nat.add_assoc,placed (11+j) (by omega)];cases kind <;> interval_cases j <;> rfl)
    (addressed kind s) addressPC (1+(1+fuel)) regions
    (CellSetSmall64Safety.safe whole regions (addressed kind s) (by
      have pointer := CellAddress64.cell_pointer kind .destination s heap index base counter
      change (addressed kind s).getReg .x20=(Cell.mk kind index).pointer heap at pointer
      rw [pointer]
      exact access ⟨kind,index⟩ inside))
  have incrementRun := ordinary_step whole (written kind s) (1+fuel) regions (.ADDI .x21 .x21 1)
    (fetch_of_code whole (written kind s) (start+15) _ (by omega) writtenPC
      (by rw [placed 15 (by decide)];cases kind <;> rfl))
    (by cases regions <;> rfl) rfl
  have branchRun := ordinary_step whole (advanced kind s) fuel regions (.BLTU .x21 .x22 (-64))
    (fetch_of_code whole (advanced kind s) (start+16) _ (by omega) advancedPC
      (by rw [placed 16 (by decide)];cases kind <;> rfl))
    (by cases regions <;> rfl) rfl
  have incrementEq : execute whole (1+(1+fuel)) (written kind s) regions=
      (execute whole (1+fuel) (advanced kind s) regions).charge 1 := by
    simpa only [advanced,increment,Nat.add_comm,show instructionCycles (.base (.ADDI .x21 .x21 1))=1 from rfl] using incrementRun
  have branchEq : execute whole (1+fuel) (advanced kind s) regions=
      (execute whole fuel (round kind s) regions).charge 1 := by
    simpa only [round,branch,Nat.add_comm,show instructionCycles (.base (.BLTU .x21 .x22 (-64)))=1 from rfl] using branchRun
  change execute whole (11+(4+(1+(1+fuel)))) s regions=
    (execute whole (4+(1+(1+fuel))) (addressed kind s) regions).charge 12 at addressRun
  change execute whole (4+(1+(1+fuel))) (addressed kind s) regions=
    (execute whole (1+(1+fuel)) (written kind s) regions).charge 4 at writeRun
  rw [show 17+fuel=11+(4+(1+(1+fuel))) by omega,addressRun,writeRun,incrementEq,branchEq,charge_add,charge_add,charge_add]

theorem loop_run (kind : Kind) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+17<2^40) (placed : BodyPlaced whole start kind) (heap count : Nat) (s : State) (index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (counter : s.getReg .x21=BitVec.ofNat 64 index)
    (limit : s.getReg .x22=BitVec.ofNat 64 kind.count) (total : index+count=kind.count)
    (pc : s.pc=loopPC start count) (access : Access whole regions heap) :
    Cps whole regions s (repeatRounds kind count s) (17*count) (18*count) ∧
      (repeatRounds kind count s).pc=pcAt (start+17) := by
  induction count generalizing s index with
  | zero =>
    constructor
    · intro fuel
      simpa only [Nat.mul_zero,Nat.zero_add,repeat_zero] using (charge_zero (execute whole fuel s regions)).symm
    · simpa only [repeat_zero,loopPC,ite_true] using pc
  | succ count ih =>
    have startPC : s.pc=pcAt start := by simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    have nextPC := round_pc kind s start index count counter limit (by omega) startPC
    have rest := ih (round kind s) (index+1) ((round_register kind s .x29 (by simp)).trans base)
      (round_index kind s index counter) ((round_register kind s .x22 (by simp)).trans limit) (by omega) nextPC
    constructor
    · have first := round_at kind whole regions start bounded placed s heap index base counter (by omega) startPC access
      have combined := first.trans rest.1
      simpa only [repeat_succ,Nat.mul_succ,show 17+17*count=17*count+17 by omega,
        show 18+18*count=18*count+18 by omega] using combined
    · rw [repeat_succ]
      exact rest.2

end HermiteSVP.Lll.CellClear64
