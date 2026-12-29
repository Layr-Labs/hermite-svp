import Submission.Digit32MemoryLists

namespace HermiteSVP.Lll.Digit32MultiplyRow
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution LimbMemory SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def setupBlock : List Instr := [.LD .x10 .x24 0,.ADDI .x11 .x0 0,.ADDI .x18 .x25 0,
  .ADDI .x20 .x27 0,.ADDI .x26 .x23 0]
def tailBlock : List Instr := [.SD .x20 .x11 0,.ADDI .x24 .x24 8,.ADDI .x27 .x27 8,.ADDI .x22 .x22 (-1)]
def setup (s : State) : State := runBlock setupBlock s
def core (count : Nat) (s : State) : State := Digit32Loop.repeatRounds .mac count (setup s)
def advance (s : State) : State := runBlock tailBlock s
def finish (s : State) : State := execInstrBr (advance s) (.BNE .x22 .x0 (-88))
def row (count : Nat) (s : State) : State := finish (core count s)

theorem setup_memory (s : State) : (setup s).mem=s.mem := rfl

theorem setup_inputs (s : State) :
    (setup s).getReg .x10=s.getMem (s.getReg .x24) ∧ (setup s).getReg .x11=0 ∧
    (setup s).getReg .x18=s.getReg .x25 ∧ (setup s).getReg .x20=s.getReg .x27 ∧
    (setup s).getReg .x26=s.getReg .x23 := by
  simp [setup,setupBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.getMem,MachineState.setPC,signExtend12]

theorem setup_register (s : State) (r : Reg) (apart : r∉[.x10,.x11,.x18,.x20,.x26]) :
    (setup s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl

theorem setup_pc (s : State) : (setup s).pc=s.pc+20 := by
  simp [setup,setupBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem core_pointer (count : Nat) (s : State) :
    (core count s).getReg .x20=s.getReg .x27+BitVec.ofNat 64 (8*count) := by
  rw [core,(Digit32Loop.repeat_pointers .mac count (setup s)).2,(setup_inputs s).2.2.2.1]

private theorem branch_memory (s : State) (r1 r2 : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 offset)).mem=s.mem := by
  simp only [execInstrBr];split <;> rfl

private theorem branch_register (s : State) (r1 r2 r : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 offset)).getReg r=s.getReg r := by
  simp only [execInstrBr];split <;> rfl

theorem finish_memory (s : State) : (finish s).mem=(s.setMem (s.getReg .x20) (s.getReg .x11)).mem := by
  rw [finish,branch_memory]
  simp [advance,tailBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,signExtend12]

theorem finish_register (s : State) (r : Reg) (apart : r∉[.x24,.x27,.x22]) :
    (finish s).getReg r=s.getReg r := by
  rw [finish,branch_register]
  cases r <;> simp at apart <;> rfl

theorem finish_pointers (s : State) :
    (finish s).getReg .x24=s.getReg .x24+8 ∧
    (finish s).getReg .x27=s.getReg .x27+8 ∧
    (finish s).getReg .x22=s.getReg .x22-1 := by
  simp only [finish,branch_register]
  refine ⟨rfl,rfl,?_⟩
  change s.getReg .x22+signExtend12 (-1)=s.getReg .x22-1
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem row_register (count : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x18,.x20,.x26,.x24,.x27,.x22]) :
    (row count s).getReg r=s.getReg r := by
  rw [row,finish_register _ r (by simp_all),core,
    Digit32Loop.repeat_register .mac count (setup s) r (by simp_all),setup_register s r (by simp_all)]

theorem row_pointers (count : Nat) (s : State) :
    (row count s).getReg .x24=s.getReg .x24+8 ∧
    (row count s).getReg .x27=s.getReg .x27+8 ∧
    (row count s).getReg .x22=s.getReg .x22-1 := by
  rw [row]
  have h := finish_pointers (core count s)
  simpa only [core,Digit32Loop.repeat_register .mac count (setup s) .x24 (by simp),
    Digit32Loop.repeat_register .mac count (setup s) .x27 (by simp),
    Digit32Loop.repeat_register .mac count (setup s) .x22 (by simp),
    setup_register s .x24 (by simp),setup_register s .x27 (by simp),setup_register s .x22 (by simp)] using h

def rowWords (count : Nat) (s : State) : List Word :=
  fullMac (s.getMem (s.getReg .x24)) (s.readWords (s.getReg .x25) count)
    (s.readWords (s.getReg .x27) count)

theorem setup_result (count : Nat) (s : State) :
    Digit32Loop.result .mac (setup s) count=
      macDigits (s.getMem (s.getReg .x24)) (s.readWords (s.getReg .x25) count)
        (s.readWords (s.getReg .x27) count) 0 := by
  unfold Digit32Loop.result Digit32Loop.Kind.array
  rw [(setup_inputs s).1,(setup_inputs s).2.1,(setup_inputs s).2.2.1,(setup_inputs s).2.2.2.1,
    readWords_of_mem_eq _ _ (setup_memory s),readWords_of_mem_eq _ _ (setup_memory s)]

theorem rowWords_length (count : Nat) (s : State) : (rowWords count s).length=count+1 := by
  have h := Digit32Loop.result_length .mac (setup s) count
  rw [setup_result] at h
  simpa only [rowWords,fullMac,List.length_append,List.length_singleton,h]

theorem row_memory (count : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*count≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) count) :
    (row count s).mem=(s.writeWords (s.getReg .x27) (rowWords count s)).mem := by
  have inputs := setup_inputs s
  have effect := Digit32Loop.repeat_effect .mac count (setup s)
    (by rw [inputs.2.2.2.1];exact nowrap)
    (by rw [inputs.2.2.2.1,inputs.2.2.1];exact apart)
  rw [setup_result] at effect
  have len := Digit32Loop.result_length .mac (setup s) count
  rw [setup_result] at len
  rw [row,finish_memory,core_pointer,core,effect.2]
  have same := Digit32MemoryLists.store_same_memory _ _ effect.1
    (s.getReg .x27+BitVec.ofNat 64 (8*count))
    (macDigits (s.getMem (s.getReg .x24)) (s.readWords (s.getReg .x25) count)
      (s.readWords (s.getReg .x27) count) 0).2
  rw [same]
  rw [inputs.2.2.2.1]
  have baseSame := Digit32Loop.writeWords_mem_eq _ _ (setup_memory s) (s.getReg .x27)
    (macDigits (s.getMem (s.getReg .x24)) (s.readWords (s.getReg .x25) count)
      (s.readWords (s.getReg .x27) count) 0).1
  rw [Digit32MemoryLists.store_same_memory _ _ baseSame]
  rw [rowWords,fullMac,Digit32MemoryLists.append_one_memory,len]

theorem row_array (count : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*(count+1)≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) count) :
    (row count s).readWords (s.getReg .x27) (count+1)=rowWords count s := by
  have effect := row_memory count s (by omega) apart
  have h := readWords_of_write_effect s (row count s) (s.getReg .x27) (rowWords count s)
    effect (by simpa only [rowWords_length] using nowrap)
  simpa only [rowWords_length] using h

private theorem frame_of_effect (s t : State) (pointer : Word) (ws : List Word) (address : Word)
    (effect : t.mem=(s.writeWords pointer ws).mem)
    (outside : ∀i<ws.length,address≠pointer+BitVec.ofNat 64 (8*i)) :
    t.getMem address=s.getMem address := by
  have h := congrArg (fun m => m address) effect
  change t.getMem address=(s.writeWords pointer ws).getMem address at h
  rw [h]
  exact writeWords_frame s pointer ws address outside

theorem row_frame (count : Nat) (s : State)
    (nowrap : (s.getReg .x27).toNat+8*count≤2^64)
    (apart : Digit32Loop.Separate (s.getReg .x27) (s.getReg .x25) count)
    (address : Word) (outside : ∀i<count+1,address≠s.getReg .x27+BitVec.ofNat 64 (8*i)) :
    (row count s).getMem address=s.getMem address := by
  exact frame_of_effect s (row count s) (s.getReg .x27) (rowWords count s) address
    (row_memory count s nowrap apart) (by simpa only [rowWords_length] using outside)

end HermiteSVP.Lll.Digit32MultiplyRow
