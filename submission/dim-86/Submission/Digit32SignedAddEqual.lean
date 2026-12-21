import Submission.Digit32SignedAddMagnitudeComplete

namespace HermiteSVP.Lll.Digit32SignedAdd.Equal
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory LimbArithmetic SignedMemory Digit32 StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def block : List Instr := [.SD .x20 .x0 0,.ADDI .x31 .x0 1,.ADDI .x28 .x0 0,.ADDI .x19 .x23 0]
def beforeJump (s : State) : State := runBlock block s
def initialized (s : State) : State := execInstrBr (beforeJump s) (.JAL .x0 168)
def completed (s : State) : State := Digit32TrimCell.run 1 (initialized s)
def steps (s : State) : Nat := 5+Digit32TrimCell.steps 1 (initialized s)

theorem initialized_memory (s : State) : (initialized s).mem=(s.setMem (s.getReg .x20) 0).mem := by
  simp [initialized,beforeJump,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,signExtend12]

theorem initialized_register (s : State) (r : Reg) (apart : r∉[.x19,.x28,.x31]) :
    (initialized s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem initialized_fields (s : State) (base : s.getReg .x23=s.getReg .x20) :
    (initialized s).getReg .x19=s.getReg .x20 ∧ (initialized s).getReg .x20=s.getReg .x20 ∧
    (initialized s).getReg .x31=1 ∧ (initialized s).getReg .x28=0 := by
  simp [initialized,beforeJump,block,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,signExtend12] at base ⊢
  exact base

theorem initialized_words (s : State) : (initialized s).readWords (s.getReg .x20) 1=[0] := by
  rw [readWords_of_mem_eq _ _ (initialized_memory s)]
  simp [MachineState.readWords_succ,MachineState.readWords_zero,MachineState.getMem,MachineState.setMem]

theorem initialized_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 62) :
    (initialized s).pc=pcAt start 108 := by
  have advance := block_pc block (SignedControl.advances_of_all _ (by rfl)) s
  change (beforeJump s).pc=s.pc+16 at advance
  change (beforeJump s).pc+168=_
  rw [advance,pc,BitVec.add_assoc]
  exact pcAt_add start 62 46

theorem prefix_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 62)
    (permit : MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (align : accessValid (s.getReg .x20) 8=true) : Cps whole regions s (beforeJump s) 4 := by
  intro fuel
  apply block_at block (SignedControl.advances_of_all _ (by rfl)) whole (start+62) (by change _+4<2^40;omega)
  · intro j hj
    have small : j<4 := hj
    rw [show start+62+j=start+(62+j) by omega,placed (62+j) (by change j<4 at hj;omega)]
    interval_cases j <;> rfl
  · exact pc
  · have store : instructionMemoryAllowed regions whole s (.base (.SD .x20 .x0 0))=true := by
      have h : MemoryCopy.allows regions whole (s.getReg .x20+signExtend12 0) true=true := by simpa [signExtend12] using permit
      cases regions <;> exact h
    have executeStore : ordinaryStep s (.base (.SD .x20 .x0 0))=some (execInstrBr s (.SD .x20 .x0 0)) := by
      change (if accessValid (s.getReg .x20+signExtend12 0) 8 then some _ else none)=_
      simpa [signExtend12,align]
    have h1 := FixedMemorySafety.pure_ok whole regions (execInstrBr s (.SD .x20 .x0 0)) (.ADDI .x31 .x0 1) rfl
    have h2 := FixedMemorySafety.pure_ok whole regions
      (execInstrBr (execInstrBr s (.SD .x20 .x0 0)) (.ADDI .x31 .x0 1)) (.ADDI .x28 .x0 0) rfl
    have h3 := FixedMemorySafety.pure_ok whole regions
      (execInstrBr (execInstrBr (execInstrBr s (.SD .x20 .x0 0)) (.ADDI .x31 .x0 1)) (.ADDI .x28 .x0 0)) (.ADDI .x19 .x23 0) rfl
    exact ⟨store,executeStore,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,True.intro⟩

theorem initialized_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 62)
    (permit : MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (align : accessValid (s.getReg .x20) 8=true) : Cps whole regions s (initialized s) 5 := by
  apply Cps.trans (b:=1) (prefix_cps whole regions start bounded placed s pc permit align)
  intro fuel
  have p := block_pc block (SignedControl.advances_of_all _ (by rfl)) s
  change (beforeJump s).pc=s.pc+16 at p
  have here : (beforeJump s).pc=pcAt start 66 := by rw [p,pc];exact pcAt_add start 62 4
  have h := ordinary_step whole (beforeJump s) fuel regions (.JAL .x0 168)
    (fetch_of_code whole (beforeJump s) (start+66) _ (by omega) here (by rw [placed 66 (by decide)];rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,initialized,show instructionCycles (.base (.JAL .x0 168))=1 from rfl] using h

theorem completed_value (s : State) (base : s.getReg .x23=s.getReg .x20)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8≤2^64) :
    Digit32Cell.value (completed s) (s.getReg .x20)=0 := by
  have fields := initialized_fields s base
  have ptr : (initialized s).getReg .x20=(initialized s).getReg .x19+BitVec.ofNat 64 (8*(1-1)) := by
    rw [fields.1,fields.2.1];bv_omega
  have h := Digit32TrimCell.run_value 1 (by decide) (by decide) (initialized s) fields.2.2.1 ptr false fields.2.2.2
    (by rw [fields.1];exact room) (by rw [fields.1];exact space)
  rw [fields.1,initialized_words] at h
  exact h

theorem completed_valid (s : State) (capacity : Nat) (fits : 1≤capacity) (base : s.getReg .x23=s.getReg .x20)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8≤2^64) :
    Digit32Cell.Valid (completed s) (s.getReg .x20) capacity := by
  have fields := initialized_fields s base
  have ptr : (initialized s).getReg .x20=(initialized s).getReg .x19+BitVec.ofNat 64 (8*(1-1)) := by
    rw [fields.1,fields.2.1];bv_omega
  have h := Digit32TrimCell.run_valid 1 capacity (by decide) (by decide) fits (initialized s) fields.2.2.1 ptr false fields.2.2.2
    (by rw [fields.1];exact room) (by rw [fields.1];exact space)
    (by rw [fields.1,initialized_words];intro w hw;have z : w=0 := List.mem_singleton.mp hw
        subst w
        change (0 : Nat)<2^32
        decide)
  rw [fields.1] at h
  exact h

theorem steps_bound (s : State) : steps s≤15 := by
  have h := Digit32TrimCell.steps_bound 1 (initialized s) (by decide)
  unfold steps
  omega


theorem completed_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x19,.x20,.x28,.x31]) :
    (completed s).getReg r=s.getReg r := by
  have a : r∉[.x2,.x3,.x20,.x28,.x31] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  have b : r∉[.x19,.x28,.x31] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  exact (Digit32TrimCell.run_register _ _ r a).trans (initialized_register s r b)

theorem completed_pointer (s : State) (base : s.getReg .x23=s.getReg .x20) :
    (completed s).getReg .x20=s.getReg .x20 :=
  (Digit32TrimCell.run_pointer 1 _).trans (initialized_fields s base).1

theorem completed_pc (s : State) (base : s.getReg .x23=s.getReg .x20)
    (start : Nat) (pc : s.pc=pcAt start 62) : (completed s).pc=pcAt start 121 := by
  have fields := initialized_fields s base
  have ptr : (initialized s).getReg .x20=(initialized s).getReg .x19+BitVec.ofNat 64 (8*(1-1)) := by
    rw [fields.1,fields.2.1];bv_omega
  have h := Digit32TrimCell.run_pc 1 (by decide) (by decide) (initialized s) fields.2.2.1 ptr (start+108)
    (initialized_pc s start pc)
  have target : Digit32Trim.atPC (start+108) 13=pcAt start 121 := by
    unfold Digit32Trim.atPC pcAt
    congr 1
  exact h.trans target

theorem completed_frame (s : State) (base : s.getReg .x23=s.getReg .x20) (address : Word)
    (apartOut : address≠s.getReg .x20) (apartLength : address≠s.getReg .x20-16) (apartSign : address≠s.getReg .x20-8) :
    (completed s).getMem address=s.getMem address := by
  have fields := initialized_fields s base
  have h := Digit32TrimCell.run_frame 1 (by decide) (initialized s) fields.2.2.1 address
    (by rw [fields.1];exact apartLength) (by rw [fields.1];exact apartSign)
  have frame : (initialized s).getMem address=s.getMem address := by
    change (initialized s).mem address=s.mem address
    rw [initialized_memory]
    simp [MachineState.setMem,apartOut]
  exact h.trans frame

theorem completed_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 62)
    (base : s.getReg .x23=s.getReg .x20)
    (permit : MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (read : MemoryCopy.allows regions whole (s.getReg .x20) false=true)
    (align : accessValid (s.getReg .x20) 8=true)
    (lengthPermit : MemoryCopy.allows regions whole (s.getReg .x20-16) true=true)
    (signPermit : MemoryCopy.allows regions whole (s.getReg .x20-8) true=true)
    (lengthAligned : accessValid (s.getReg .x20-16) 8=true)
    (signAligned : accessValid (s.getReg .x20-8) 8=true) :
    Cps whole regions s (completed s) (steps s) := by
  have fields := initialized_fields s base
  have ptr : (initialized s).getReg .x20=(initialized s).getReg .x19+BitVec.ofNat 64 (8*(1-1)) := by
    rw [fields.1,fields.2.1];bv_omega
  apply Cps.trans (initialized_cps whole regions start bounded placed s pc permit align)
  intro fuel
  apply Digit32TrimCell.run_at whole (start+108) (by omega)
    (by intro j hj;rw [show start+108+j=start+(108+j) by omega,placed (108+j) (by omega)];interval_cases j <;> rfl)
    regions 1 (by decide) (by decide) (initialized s) fields.2.2.1 ptr (initialized_pc s start pc)
  · intro i hi
    have zero : i=0 := by omega
    subst i
    rw [fields.1]
    simpa only [Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using And.intro read align
  · rw [fields.1];exact lengthPermit
  · rw [fields.1];exact signPermit
  · rw [fields.1];exact lengthAligned
  · rw [fields.1];exact signAligned

end HermiteSVP.Lll.Digit32SignedAdd.Equal
