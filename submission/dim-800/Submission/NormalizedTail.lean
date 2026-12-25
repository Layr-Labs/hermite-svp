import Submission.NormalizedRoundExecution

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedTail
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
open NormalizedPrefix (advance_index)

def jumpInstruction : Instr := .JAL .x0 2096804#21
def jumpState (s : State) (off : BitVec 21) : State := execInstrBr s (.JAL .x0 off)

def done (s : State) : Bool := s.getReg .x23==0
def branch (s : State) : State := execInstrBr s (.BEQ .x23 .x0 16)
def decrementBlock : List Instr := [.ADDI .x23 .x23 (-1),.ADDI .x24 .x24 (-8)]
def decremented (s : State) : State := runBlock decrementBlock (branch s)
def state (s : State) : State :=
  if done s then branch s else jumpState (decremented s) 2096804#21
def steps (s : State) : Nat := if done s then 1 else 4

theorem jump_regs (s : State) (off : BitVec 21) : (jumpState s off).regs=s.regs := by
  rfl
theorem jump_getReg (s : State) (off : BitVec 21) (r : Reg) : (jumpState s off).getReg r=s.getReg r := by
  have h := congrArg (fun registers => registers r) (jump_regs s off)
  cases r <;> first | rfl | exact h
theorem jump_memory (s : State) (off : BitVec 21) : (jumpState s off).mem=s.mem := by
  rfl

theorem branch_regs (s : State) : (branch s).regs=s.regs := by
  simp [branch,execInstrBr,MachineState.setPC,apply_ite]
theorem branch_getReg (s : State) (r : Reg) : (branch s).getReg r=s.getReg r := by
  cases r <;> simp [MachineState.getReg,branch_regs]
theorem branch_memory (s : State) : (branch s).mem=s.mem := by
  simp [branch,execInstrBr,MachineState.setPC,apply_ite]
theorem decrement_memory (s : State) : (decremented s).mem=s.mem := by
  change (branch s).mem=s.mem
  exact branch_memory s
theorem decrement_counter (s : State) : (decremented s).getReg .x23=s.getReg .x23-1 := by
  change (branch s).getReg .x23+signExtend12 (-1 : BitVec 12)=_
  rw [branch_getReg]
  simp [signExtend12]
  bv_omega
theorem decrement_window (s : State) : (decremented s).getReg .x24=s.getReg .x24-8 := by
  change (branch s).getReg .x24+signExtend12 (-8 : BitVec 12)=_
  rw [branch_getReg]
  simp [signExtend12]
  bv_omega
theorem decrement_reserved (s : State) (r : Reg) (apart : r≠.x23 ∧ r≠.x24) :
    (decremented s).getReg r=s.getReg r := by
  have effect : (runBlock decrementBlock (branch s)).getReg r=(branch s).getReg r := by
    cases r <;> simp_all [decrementBlock,runBlock,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC]
  exact effect.trans (branch_getReg s r)

theorem state_memory (s : State) : (state s).mem=s.mem := by
  unfold state
  split
  · exact branch_memory s
  · rw [jump_memory,decrement_memory]
theorem state_reserved (s : State) (r : Reg) (apart : r≠.x23 ∧ r≠.x24) :
    (state s).getReg r=s.getReg r := by
  unfold state
  split
  · exact branch_getReg s r
  · rw [jump_getReg,decrement_reserved s r apart]
theorem state_counter (s : State) (more : done s=false) : (state s).getReg .x23=s.getReg .x23-1 := by
  simp only [state,more,Bool.false_eq_true,ite_false]
  rw [jump_getReg,decrement_counter]
theorem state_window (s : State) (more : done s=false) : (state s).getReg .x24=s.getReg .x24-8 := by
  simp only [state,more,Bool.false_eq_true,ite_false]
  rw [jump_getReg,decrement_window]

theorem branch_pc_done (s : State) (finished : done s=true) : (branch s).pc=s.pc+16 := by
  change (if s.getReg .x23==0 then s.setPC (s.pc+16) else s.setPC (s.pc+4)).pc=_
  change (s.getReg .x23==0)=true at finished
  rw [if_pos finished]
  rfl
theorem branch_pc_more (s : State) (more : done s=false) : (branch s).pc=s.pc+4 := by
  change (if s.getReg .x23==0 then s.setPC (s.pc+16) else s.setPC (s.pc+4)).pc=_
  change (s.getReg .x23==0)=false at more
  rw [more]
  rfl
theorem decrement_advances : ∀ i∈decrementBlock, Advances i :=
  SignedControl.advances_of_all _ (by rfl)
theorem decrement_pc (s : State) : (decremented s).pc=(branch s).pc+8 :=
  block_pc decrementBlock decrement_advances (branch s)

theorem state_pc (s : State) (start : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+97))) :
    (state s).pc=BitVec.ofNat 64 (4096+4*(start+(if done s then 101 else 13))) := by
  cases finished : done s
  · simp only [state,finished,Bool.false_eq_true,ite_false]
    change (decremented s).pc+signExtend21 (-348 : BitVec 21)=_
    rw [decrement_pc,branch_pc_more s finished,pc]
    simp [BitVec.ofNat_add,BitVec.ofNat_mul,signExtend21]
    bv_omega
  · simp only [state,finished,ite_true]
    exact (branch_pc_done s finished).trans (advance_index _ start 97 4 pc)

theorem tail_at (image : Image) (start : Nat) (bounded : start+101<2^40)
    (codeAt : ∀ j<101,image.code[start+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+97))) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (steps s+fuel) s regions=
      (execute image fuel (state s) regions).charge (steps s) := by
  have found : fetch image s=some (.base (.BEQ .x23 .x0 16)) :=
    fetch_of_code image s (start+97) _ (by omega) pc (by rw [codeAt 97 (by decide)];rfl)
  have runBranch (more : Nat) : execute image (1+more) s regions=
      (execute image more (branch s) regions).charge 1 := by
    rw [show 1+more=more+1 by omega]
    exact ordinary_step image s more regions (.BEQ .x23 .x0 16) found (by cases regions <;> rfl) (by rfl)
  cases finished : done s
  · have branchPC : (branch s).pc=BitVec.ofNat 64 (4096+4*(start+98)) :=
      (branch_pc_more s finished).trans (advance_index _ start 97 1 pc)
    have runDecrement (more : Nat) : execute image (2+more) (branch s) regions=
        (execute image more (decremented s) regions).charge 2 := by
      exact registerBlock_at decrementBlock
        (by intro i member;simp only [decrementBlock,List.mem_cons,List.not_mem_nil,or_false] at member
            rcases member with rfl|rfl <;> rfl)
        image (start+98) (by change start+98+2<2^40;omega)
        (by intro j hj;change j<2 at hj
            rw [show start+98+j=start+(98+j) by omega,codeAt (98+j) (by omega)]
            interval_cases j <;> rfl)
        _ branchPC more regions
    have decrementPC : (decremented s).pc=BitVec.ofNat 64 (4096+4*(start+100)) :=
      (decrement_pc s).trans (advance_index _ start 98 2 branchPC)
    have jump : fetch image (decremented s)=some (.base jumpInstruction) :=
      fetch_of_code image _ (start+100) _ (by omega) decrementPC (by rw [codeAt 100 (by decide)];rfl)
    have runJump : execute image (1+fuel) (decremented s) regions=
        (execute image fuel (jumpState (decremented s) 2096804#21) regions).charge 1 := by
      rw [show 1+fuel=fuel+1 by omega]
      simpa only [jumpState,jumpInstruction,instructionCycles] using
        (ordinary_step image _ fuel regions jumpInstruction jump (by cases regions <;> rfl) (by rfl))
    simp only [steps,state,finished,Bool.false_eq_true,ite_false]
    rw [show 4+fuel=1+(2+(1+fuel)) by omega,runBranch,runDecrement,runJump,charge_add,charge_add]
  · simp only [steps,state,finished,ite_true]
    exact runBranch fuel

theorem steps_bound (s : State) : steps s≤4 := by unfold steps;split <;> omega

end HermiteSVP.Lll.NormalizedTail

#print axioms HermiteSVP.Lll.NormalizedTail.state_pc
#print axioms HermiteSVP.Lll.NormalizedTail.tail_at
#print axioms HermiteSVP.Lll.NormalizedTail.state_memory
#print axioms HermiteSVP.Lll.NormalizedTail.state_reserved
