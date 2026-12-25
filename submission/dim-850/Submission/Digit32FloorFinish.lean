import Submission.Digit32FloorPost

namespace HermiteSVP.Lll.Digit32Floor.Post
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory LimbArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def tested (s : State) : State := execInstrBr (restore s) (.BEQ .x11 .x0 16)
def finish (s : State) : State := prepare (if s.getReg .x11=0 then tested s else append (tested s))
def finishSteps (s : State) : Nat := if s.getReg .x11=0 then 3 else 6

private theorem beq_data (s : State) (rs rt : Reg) (offset : BitVec 13) :
    MachineData.DataEq (execInstrBr s (.BEQ rs rt offset)) s := by
  simp only [execInstrBr]
  split <;> exact ⟨rfl,rfl⟩

theorem tested_memory (s : State) : (tested s).mem=s.mem :=
  (beq_data (restore s) .x11 .x0 16).mem.trans (restore_memory s)

theorem tested_register (s : State) (r : Reg) (apart : r≠.x19) :
    (tested s).getReg r=s.getReg r :=
  ((beq_data (restore s) .x11 .x0 16).getReg r).trans (restore_register s r (by simpa using apart))

theorem tested_base (s : State) : (tested s).getReg .x19=s.getMem (s.getReg .x17+16) :=
  ((beq_data (restore s) .x11 .x0 16).getReg .x19).trans (restore_pointer s)

theorem tested_pc (s : State) (offset : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+232))) :
    (tested s).pc=if s.getReg .x11=0 then BitVec.ofNat 64 (4096+4*(offset+237))
      else BitVec.ofNat 64 (4096+4*(offset+234)) := by
  have carry := restore_register s .x11 (by simp)
  change (if (restore s).getReg .x11 == 0 then (restore s).setPC ((restore s).pc+signExtend13 16)
    else (restore s).setPC ((restore s).pc+4)).pc=_
  rw [carry]
  by_cases zero : s.getReg .x11=0
  · have cond : (s.getReg .x11 == 0)=true := beq_iff_eq.mpr zero
    rw [cond,if_pos zero]
    change (restore s).pc+16=_
    rw [restore_pc,pc]
    bv_omega
  · have cond : (s.getReg .x11 == 0)=false := beq_eq_false_iff_ne.mpr zero
    rw [cond,if_neg zero]
    change (restore s).pc+4=_
    rw [restore_pc,pc]
    bv_omega

theorem tested_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+232))) (fuel : Nat)
    (regions : Option MemoryRegions) (access : Read whole regions (s.getReg .x17+16)) :
    execute whole (2+fuel) s regions=(execute whole fuel (tested s) regions).charge 2 := by
  have first := restore_at whole offset bounded placed s pc (1+fuel) regions (restore_safe whole regions s access)
  have branchPC : (restore s).pc=BitVec.ofNat 64 (4096+4*(offset+233)) := by rw [restore_pc,pc];bv_omega
  have branch := ordinary_step whole (restore s) fuel regions (.BEQ .x11 .x0 16)
    (fetch_of_code whole (restore s) (offset+233) _ (by omega) branchPC
      (by rw [placed 233 (by decide)];rfl)) (by cases regions <;> rfl) rfl
  have last : execute whole (1+fuel) (restore s) regions=(execute whole fuel (tested s) regions).charge 1 := by
    simpa only [Nat.add_comm,show instructionCycles (.base (.BEQ .x11 .x0 16))=1 from rfl,tested] using branch
  rw [show 2+fuel=1+(1+fuel) by omega,first,last,charge_add]

theorem finish_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+232))) (fuel : Nat)
    (regions : Option MemoryRegions) (access : Read whole regions (s.getReg .x17+16))
    (appendAccess : s.getReg .x11≠0 → Write whole regions (s.getReg .x20)) :
    execute whole (finishSteps s+fuel) s regions=(execute whole fuel (finish s) regions).charge (finishSteps s) := by
  by_cases zero : s.getReg .x11=0
  · have ready : (tested s).pc=BitVec.ofNat 64 (4096+4*(offset+237)) := by rw [tested_pc s offset pc,if_pos zero]
    rw [finishSteps,if_pos zero,show 3+fuel=2+(1+fuel) by omega,
      tested_at whole offset bounded placed s pc _ regions access,
      prepare_at whole offset bounded placed (tested s) ready fuel regions (prepare_safe whole regions (tested s)),charge_add]
    rw [finish,if_pos zero]
  · have ready : (tested s).pc=BitVec.ofNat 64 (4096+4*(offset+234)) := by rw [tested_pc s offset pc,if_neg zero]
    have prepared : (append (tested s)).pc=BitVec.ofNat 64 (4096+4*(offset+237)) := by rw [append_pc,ready];bv_omega
    have write : Write whole regions ((tested s).getReg .x20) := by rw [tested_register s .x20 (by decide)];exact appendAccess zero
    rw [finishSteps,if_neg zero,show 6+fuel=2+(3+(1+fuel)) by omega,
      tested_at whole offset bounded placed s pc _ regions access,
      append_at whole offset bounded placed (tested s) ready _ regions (append_safe whole regions (tested s) write),
      prepare_at whole offset bounded placed (append (tested s)) prepared fuel regions (prepare_safe whole regions (append (tested s))),charge_add,charge_add]
    rw [finish,if_neg zero]

theorem finish_pc (s : State) (offset : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+232))) :
    (finish s).pc=BitVec.ofNat 64 (4096+4*(offset+238)) := by
  by_cases zero : s.getReg .x11=0
  · rw [finish,if_pos zero,prepare_pc,tested_pc s offset pc,if_pos zero];bv_omega
  · rw [finish,if_neg zero,prepare_pc,append_pc,tested_pc s offset pc,if_neg zero];bv_omega

theorem finish_register (s : State) (r : Reg) (apart : r∉[.x19,.x20,.x31]) :
    (finish s).getReg r=s.getReg r := by
  have same : r≠.x19 := by simp_all
  by_cases zero : s.getReg .x11=0
  · rw [finish,if_pos zero,prepare_register _ r (by simp_all),tested_register s r same]
  · rw [finish,if_neg zero,prepare_register _ r (by simp_all),append_register _ r (by simp_all),tested_register s r same]

theorem finish_base (s : State) : (finish s).getReg .x19=s.getMem (s.getReg .x17+16) := by
  by_cases zero : s.getReg .x11=0
  · rw [finish,if_pos zero,prepare_register _ .x19 (by simp),tested_base]
  · rw [finish,if_neg zero,prepare_register _ .x19 (by simp),append_register _ .x19 (by simp),tested_base]

theorem finish_pointer (s : State) : (finish s).getReg .x20=
    if s.getReg .x11=0 then s.getReg .x20-8 else s.getReg .x20 := by
  by_cases zero : s.getReg .x11=0
  · rw [finish,if_pos zero,if_pos zero,prepare_pointer,tested_register s .x20 (by decide)]
  · rw [finish,if_neg zero,if_neg zero,prepare_pointer,(append_fields _).2,tested_register s .x20 (by decide)]
    exact BitVec.add_sub_cancel _ _

theorem finish_count (s : State) : (finish s).getReg .x31=
    if s.getReg .x11=0 then s.getReg .x31 else s.getReg .x31+1 := by
  by_cases zero : s.getReg .x11=0
  · rw [finish,if_pos zero,if_pos zero,prepare_register _ .x31 (by simp),tested_register s .x31 (by decide)]
  · rw [finish,if_neg zero,if_neg zero,prepare_register _ .x31 (by simp),(append_fields _).1,tested_register s .x31 (by decide)]

theorem finish_memory (s : State) : (finish s).mem=
    if s.getReg .x11=0 then s.mem else (s.setMem (s.getReg .x20) (s.getReg .x11)).mem := by
  by_cases zero : s.getReg .x11=0
  · rw [finish,if_pos zero,if_pos zero,prepare_memory,tested_memory]
  · rw [finish,if_neg zero,if_neg zero,prepare_memory,append_memory,
      tested_register s .x20 (by decide),tested_register s .x11 (by decide)]
    simp only [MachineState.setMem,tested_memory]

private theorem memory_same (s t : State) (address : Word) (same : t.mem=s.mem) :
    t.getMem address=s.getMem address := by
  change t.mem address=s.mem address
  rw [same]

private theorem memory_outside (s t : State) (target word address : Word)
    (same : t.mem=(s.setMem target word).mem) (outside : address≠target) :
    t.getMem address=s.getMem address := by
  have eq : t.getMem address=(s.setMem target word).getMem address := by
    change t.mem address=(s.setMem target word).mem address
    rw [same]
  exact eq.trans (MachineState.getMem_setMem_ne outside)

theorem finish_frame (s : State) (address : Word) (outside : address≠s.getReg .x20) :
    (finish s).getMem address=s.getMem address := by
  by_cases zero : s.getReg .x11=0
  · apply memory_same s (finish s) address
    rw [finish_memory,if_pos zero]
  · apply memory_outside s (finish s) (s.getReg .x20) (s.getReg .x11) address _ outside
    rw [finish_memory,if_neg zero]

end HermiteSVP.Lll.Digit32Floor.Post
