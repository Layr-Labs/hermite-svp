import Submission.Digit32CellCopyImage
import Submission.Digit32MemoryLists
import Submission.Digit32LoopMemory

namespace HermiteSVP.Lll.Digit32CellCopy
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
open Digit32SignedAdd (Cps pcAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def Placed (whole : Image) (start : Nat) : Prop := ∀i<12,whole.code[start+i]?=image.code[i]?
def bodyBlock : List Instr := [.LD .x2 .x18 0,.SD .x20 .x2 0,.ADDI .x18 .x18 8,.ADDI .x20 .x20 8,.ADDI .x21 .x21 (-1)]
def body (s : State) : State := runBlock bodyBlock s
def round (s : State) : State := execInstrBr (body s) (.BNE .x21 .x0 (-20))
def loopState (count : Nat) (s : State) : State := round^[count] s

theorem repeat_zero (s : State) : loopState 0 s=s := rfl
theorem repeat_succ (count : Nat) (s : State) : loopState (count+1) s=loopState count (round s) := Function.iterate_succ_apply round count s

private theorem bne_memory (s : State) (offset : BitVec 13) : (execInstrBr s (.BNE .x21 .x0 offset)).mem=s.mem := by
  simp only [execInstrBr];split <;> rfl
private theorem bne_register (s : State) (offset : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE .x21 .x0 offset)).getReg r=s.getReg r := by simp only [execInstrBr];split <;> rfl
private theorem bne_pc (s : State) (offset : BitVec 13) :
    (execInstrBr s (.BNE .x21 .x0 offset)).pc=if s.getReg .x21 != s.getReg .x0 then s.pc+signExtend13 offset else s.pc+4 := by
  simp only [execInstrBr];split <;> rfl

theorem round_memory (s : State) : (round s).mem=(s.setMem (s.getReg .x20) (s.getMem (s.getReg .x18))).mem := by
  rw [round,bne_memory]
  simp [body,bodyBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

theorem round_register (s : State) (r : Reg) (apart : r∉[.x2,.x18,.x20,.x21]) : (round s).getReg r=s.getReg r := by
  rw [round,bne_register]
  cases r <;> simp at apart <;> rfl

theorem round_pointers (s : State) : (round s).getReg .x18=s.getReg .x18+8 ∧
    (round s).getReg .x20=s.getReg .x20+8 ∧ (round s).getReg .x21=s.getReg .x21-1 := by
  simp only [round,bne_register]
  simp [body,bodyBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,
    MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]

theorem round_same_memory (s : State) (same : s.getReg .x20=s.getReg .x18) : (round s).mem=s.mem := by
  rw [round_memory,same,Digit32MemoryLists.store_read]

theorem repeat_register (count : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x18,.x20,.x21]) :
    (loopState count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => rw [repeat_succ];exact (ih (round s)).trans (round_register s r apart)

theorem repeat_pointers (count : Nat) (s : State) :
    (loopState count s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*count) ∧
    (loopState count s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*count) := by
  induction count generalizing s with
  | zero => simp only [repeat_zero,Nat.mul_zero,BitVec.add_zero,and_self]
  | succ count ih =>
    rw [repeat_succ]
    have h := ih (round s)
    have p := round_pointers s
    exact ⟨h.1.trans ((congrArg (fun x => x+BitVec.ofNat 64 (8*count)) p.1).trans (Digit32Loop.next_address _ count)),
      h.2.trans ((congrArg (fun x => x+BitVec.ofNat 64 (8*count)) p.2.1).trans (Digit32Loop.next_address _ count))⟩

theorem repeat_same_memory (count : Nat) (s : State) (same : s.getReg .x20=s.getReg .x18) : (loopState count s).mem=s.mem := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [repeat_succ]
    exact (ih (round s) (by rw [(round_pointers s).2.1,(round_pointers s).1,same])).trans (round_same_memory s same)

theorem round_read_source (count : Nat) (s : State)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) (count+1)) :
    (round s).readWords ((round s).getReg .x18) count=s.readWords (s.getReg .x18+8) count := by
  rw [(round_pointers s).1,readWords_of_mem_eq _ _ (round_memory s)]
  apply readWords_setMem_frame
  intro i hi
  have h := (apart 0 (by omega) (i+1) (by omega)).symm
  simpa only [Digit32Loop.next_address,Nat.mul_zero,BitVec.add_zero] using h

theorem repeat_disjoint_effect (count : Nat) (s : State)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count) :
    (loopState count s).mem=(s.writeWords (s.getReg .x20) (s.readWords (s.getReg .x18) count)).mem := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    have next := ih (round s) (by rw [(round_pointers s).2.1,(round_pointers s).1];exact Digit32Loop.Separate.tail _ _ count apart)
    rw [round_read_source count s apart,(round_pointers s).2.1] at next
    rw [repeat_succ,next,MachineState.readWords_succ,MachineState.writeWords_cons]
    exact Digit32Loop.writeWords_mem_eq _ _ (round_memory s) _ _

def Alias (out source : Word) (count : Nat) : Prop := out=source ∨ Digit32Loop.Separate out source count

theorem repeat_effect (count : Nat) (s : State) (separation : Alias (s.getReg .x20) (s.getReg .x18) count) :
    (loopState count s).mem=(s.writeWords (s.getReg .x20) (s.readWords (s.getReg .x18) count)).mem := by
  rcases separation with same|apart
  · rw [same,Digit32MemoryLists.write_read];exact repeat_same_memory count s same
  · exact repeat_disjoint_effect count s apart

theorem repeat_frame (count : Nat) (s : State) (separation : Alias (s.getReg .x20) (s.getReg .x18) count) (address : Word)
    (outside : ∀i<count,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) : (loopState count s).getMem address=s.getMem address := by
  exact (congrFun (repeat_effect count s separation) address).trans
    (writeWords_frame s (s.getReg .x20) _ address (by simpa only [readWords_length] using outside))

def Access (whole : Image) (regions : Option MemoryRegions) (source out : Word) (count : Nat) : Prop :=
  ∀i<count,MemoryCopy.allows regions whole (source+BitVec.ofNat 64 (8*i)) false=true ∧
    MemoryCopy.allows regions whole (out+BitVec.ofNat 64 (8*i)) true=true ∧
    accessValid (source+BitVec.ofNat 64 (8*i)) 8=true ∧ accessValid (out+BitVec.ofNat 64 (8*i)) 8=true

def loopPC (start count : Nat) : Word := pcAt start (if count=0 then 11 else 5)

theorem round_counter (count : Nat) (s : State) (counter : s.getReg .x21=BitVec.ofNat 64 (count+1)) :
    (round s).getReg .x21=BitVec.ofNat 64 count := by
  rw [(round_pointers s).2.2,counter,BitVec.ofNat_add];bv_omega

theorem round_pc (start count : Nat) (s : State) (bound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1)) (pc : s.pc=pcAt start 5) :
    (round s).pc=loopPC start count := by
  have next : (body s).getReg .x21=BitVec.ofNat 64 count := by
    simpa only [round,bne_register] using round_counter count s counter
  have advance := block_pc bodyBlock (SignedControl.advances_of_all _ (by rfl)) s
  change (body s).pc=s.pc+20 at advance
  rw [round,bne_pc,next,advance,pc,show (body s).getReg .x0=0#64 from rfl]
  by_cases zero : count=0
  · subst count
    change pcAt start 5+20+4=loopPC start 0
    rw [BitVec.add_assoc]
    exact Digit32SignedAdd.pcAt_add start 5 6
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0#64 := by
      intro eq;have h := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at h
      exact zero h
    have flag : ((BitVec.ofNat 64 count : Word) != 0#64)=true := bne_iff_ne.mpr nonzero
    rw [flag]
    change pcAt start 5+20+signExtend13 (-20)=loopPC start count
    rw [loopPC,ite_eq_right zero]
    change pcAt start 5+20+18446744073709551596#64=pcAt start 5
    bv_omega

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions whole (s.getReg .x18) false=true) (align : accessValid (s.getReg .x18) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.LD .x2 .x18 0))=true ∧
    ordinaryStep s (.base (.LD .x2 .x18 0))=some (execInstrBr s (.LD .x2 .x18 0)) := by
  have p : MemoryCopy.allows regions whole (s.getReg .x18+signExtend12 0) false=true := by simpa [signExtend12] using permit
  constructor
  · cases regions <;> exact p
  · change (if accessValid (s.getReg .x18+signExtend12 0) 8 then some _ else none)=_
    simp [signExtend12,align]

private theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions whole (s.getReg .x20) true=true) (align : accessValid (s.getReg .x20) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.SD .x20 .x2 0))=true ∧
    ordinaryStep s (.base (.SD .x20 .x2 0))=some (execInstrBr s (.SD .x20 .x2 0)) := by
  have p : MemoryCopy.allows regions whole (s.getReg .x20+signExtend12 0) true=true := by simpa [signExtend12] using permit
  constructor
  · cases regions <;> exact p
  · change (if accessValid (s.getReg .x20+signExtend12 0) 8 then some _ else none)=_
    simp [signExtend12,align]

theorem body_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 5)
    (read : MemoryCopy.allows regions whole (s.getReg .x18) false=true)
    (write : MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (sourceAlign : accessValid (s.getReg .x18) 8=true) (outAlign : accessValid (s.getReg .x20) 8=true) :
    Cps whole regions s (body s) 5 := by
  intro fuel
  apply block_at bodyBlock (SignedControl.advances_of_all _ (by rfl)) whole (start+5) (by change _+5<2^40;omega)
  · intro i hi
    change i<5 at hi
    rw [show start+5+i=start+(5+i) by omega,placed (5+i) (by omega)]
    interval_cases i <;> rfl
  · exact pc
  · have h0 := load_ok whole regions s read sourceAlign
    let s1 := execInstrBr s (.LD .x2 .x18 0)
    have h1 := store_ok whole regions s1 (by exact write) (by exact outAlign)
    let s2 := execInstrBr s1 (.SD .x20 .x2 0)
    have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x18 .x18 8) rfl
    let s3 := execInstrBr s2 (.ADDI .x18 .x18 8)
    have h3 := FixedMemorySafety.pure_ok whole regions s3 (.ADDI .x20 .x20 8) rfl
    let s4 := execInstrBr s3 (.ADDI .x20 .x20 8)
    have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x21 .x21 (-1)) rfl
    exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩

theorem round_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 5)
    (read : MemoryCopy.allows regions whole (s.getReg .x18) false=true)
    (write : MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (sourceAlign : accessValid (s.getReg .x18) 8=true) (outAlign : accessValid (s.getReg .x20) 8=true) :
    Cps whole regions s (round s) 6 := by
  apply Cps.trans (b:=1) (body_cps whole regions start bounded placed s pc read write sourceAlign outAlign)
  intro fuel
  have here : (body s).pc=pcAt start 10 := by
    have h := block_pc bodyBlock (SignedControl.advances_of_all _ (by rfl)) s
    change (body s).pc=s.pc+20 at h
    rw [h,pc];exact Digit32SignedAdd.pcAt_add start 5 5
  have h := ordinary_step whole (body s) fuel regions (.BNE .x21 .x0 (-20))
    (fetch_of_code whole (body s) (start+10) _ (by omega) here (by rw [placed 10 (by decide)];rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,round,show instructionCycles (.base (.BNE .x21 .x0 (-20)))=1 from rfl] using h

theorem loop_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+12<2^40)
    (placed : Placed whole start) (count : Nat) (countBound : count<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=loopPC start count)
    (access : Access whole regions (s.getReg .x18) (s.getReg .x20) count) :
    Cps whole regions s (loopState count s) (6*count) ∧ (loopState count s).pc=pcAt start 11 := by
  induction count generalizing s with
  | zero => exact ⟨Cps.zero whole regions s,pc⟩
  | succ count ih =>
    have here : s.pc=pcAt start 5 := by simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    have nextAccess : Access whole regions ((round s).getReg .x18) ((round s).getReg .x20) count := by
      intro i hi
      rw [(round_pointers s).1,(round_pointers s).2.1,Digit32Loop.next_address,Digit32Loop.next_address]
      exact access (i+1) (by omega)
    have next := ih (by omega) (round s) (round_counter count s counter) (round_pc start count s (by omega) counter here) nextAccess
    have first := access 0 (by omega)
    simp only [Nat.mul_zero,BitVec.add_zero] at first
    have step := round_cps whole regions start bounded placed s here first.1 first.2.1 first.2.2.1 first.2.2.2
    rw [repeat_succ]
    refine ⟨?_,next.2⟩
    have h := step.trans next.1
    simpa only [Nat.mul_succ,Nat.add_comm (6*count) 6] using h

end HermiteSVP.Lll.Digit32CellCopy
