import Submission.Digit32FloorIncrement
import Submission.Digit32MacLoop

namespace HermiteSVP.Lll.Digit32FloorOr
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def block : List Instr := [.LD .x2 .x18 0,.OR .x12 .x12 .x2,.ADDI .x18 .x18 8,.ADDI .x21 .x21 (-1)]
def advanced (s : State) : State := runBlock block s
def round (s : State) : State := execInstrBr (advanced s) (.BNE .x21 .x0 (-16))
def run (count : Nat) (s : State) : State := round^[count] s

theorem run_zero (s : State) : run 0 s=s := rfl
theorem run_succ (count : Nat) (s : State) : run (count+1) s=run count (round s) :=
  Function.iterate_succ_apply round count s

theorem advanced_pc (s : State) : (advanced s).pc=s.pc+16 := by
  simp [advanced,block,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem round_memory (s : State) : (round s).mem=s.mem := by
  rw [round,Digit32AddSubControl.bne_memory]
  rfl

theorem round_register (s : State) (r : Reg) (apart : r∉[.x2,.x12,.x18,.x21]) :
    (round s).getReg r=s.getReg r := by
  rw [round,Digit32AddSubControl.bne_register]
  cases r <;> simp at apart <;> rfl

theorem round_aggregate (s : State) :
    (round s).getReg .x12=s.getReg .x12 ||| s.getMem (s.getReg .x18) := by
  rw [round,Digit32AddSubControl.bne_register]
  simp [advanced,block,runBlock,execInstrBr,MachineState.setMem,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.getMem,signExtend12]

theorem advanced_pointers (s : State) :
    (advanced s).getReg .x18=s.getReg .x18+8 ∧
    (advanced s).getReg .x21=s.getReg .x21-1 := by
  refine ⟨rfl,?_⟩
  change s.getReg .x21+signExtend12 (-1)=s.getReg .x21-1
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem round_pointers (s : State) :
    (round s).getReg .x18=s.getReg .x18+8 ∧
    (round s).getReg .x21=s.getReg .x21-1 := by
  simpa only [round,Digit32AddSubControl.bne_register] using advanced_pointers s

theorem round_counter (s : State) (count : Nat)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1)) :
    (round s).getReg .x21=BitVec.ofNat 64 count := by
  rw [(round_pointers s).2,counter,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

def loopPC (offset count : Nat) : Word :=
  if count=0 then BitVec.ofNat 64 (4096+4*(offset+213)) else BitVec.ofNat 64 (4096+4*(offset+208))

theorem round_pc (s : State) (offset count : Nat) (bound : count<2^64)
    (counter : s.getReg .x21=BitVec.ofNat 64 (count+1))
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+208))) :
    (round s).pc=loopPC offset count := by
  have countEq : (advanced s).getReg .x21=BitVec.ofNat 64 count := by
    rw [(advanced_pointers s).2,counter,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  change (if (advanced s).getReg .x21 != 0 then (advanced s).setPC ((advanced s).pc+signExtend13 (-16))
    else (advanced s).setPC ((advanced s).pc+4)).pc=_
  rw [countEq]
  by_cases zero : count=0
  · subst count
    change (advanced s).pc+4=loopPC offset 0
    rw [advanced_pc,pc,loopPC,if_pos rfl]
    have eq : 4096+4*(offset+208)+16+4=4096+4*(offset+213) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0 := by
      intro same
      have equal := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at equal
      exact zero equal
    have unequal : ((BitVec.ofNat 64 count : Word) != 0)=true := by simpa only [bne_iff_ne] using nonzero
    rw [unequal]
    change (advanced s).pc+(-16 : Word)=loopPC offset count
    rw [advanced_pc,pc,loopPC,if_neg zero]
    rw [BitVec.add_assoc,show (16 : Word)+(-16 : Word)=0#64 by decide,BitVec.add_zero]

theorem safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (aligned : accessValid (s.getReg .x18) 8=true) : Safe image regions block s := by
  have p0 : instructionMemoryAllowed regions image s (.base (.LD .x2 .x18 0))=true := by
    have full : MemoryCopy.allows regions image (s.getReg .x18+signExtend12 0) false=true := by
      simpa [signExtend12] using permit
    cases regions <;> exact full
  have a0 : ordinaryStep s (.base (.LD .x2 .x18 0))=some (execInstrBr s (.LD .x2 .x18 0)) := by
    change (if accessValid (s.getReg .x18+signExtend12 0) 8 then some _ else none)=_
    simpa [signExtend12,aligned]
  let s1 := execInstrBr s (.LD .x2 .x18 0)
  have p1 := FixedMemorySafety.pure_ok image regions s1 (.OR .x12 .x12 .x2) rfl
  let s2 := execInstrBr s1 (.OR .x12 .x12 .x2)
  have p2 := FixedMemorySafety.pure_ok image regions s2 (.ADDI .x18 .x18 8) rfl
  let s3 := execInstrBr s2 (.ADDI .x18 .x18 8)
  have p3 := FixedMemorySafety.pure_ok image regions s3 (.ADDI .x21 .x21 (-1)) rfl
  exact ⟨p0,a0,p1.1,p1.2,p2.1,p2.2,p3.1,p3.2,True.intro⟩

theorem round_at (image : Image) (offset : Nat) (bounded : offset+251<2^40)
    (codeAt : ∀j<251,image.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+208)))
    (fuel : Nat) (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions image (s.getReg .x18) false=true)
    (aligned : accessValid (s.getReg .x18) 8=true) :
    execute image (5+fuel) s regions=(execute image fuel (round s) regions).charge 5 := by
  have blockAt : execute image (4+(1+fuel)) s regions=
      (execute image (1+fuel) (advanced s) regions).charge 4 := by
    apply block_at block (by intro i h; simp [block] at h;rcases h with rfl|rfl|rfl|rfl <;> intro t <;> rfl)
      image (offset+208) (by change offset+208+4<2^40;omega)
    · intro j hj
      change j<4 at hj
      rw [show offset+208+j=offset+(208+j) by omega,codeAt (208+j) (by omega)]
      interval_cases j <;> rfl
    · exact pc
    · exact safe image regions s permit aligned
  have branchPC : (advanced s).pc=BitVec.ofNat 64 (4096+4*(offset+212)) := by
    rw [advanced_pc,pc]
    have eq : 4096+4*(offset+208)+16=4096+4*(offset+212) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have branchAt := ordinary_step image (advanced s) fuel regions (.BNE .x21 .x0 (-16))
    (fetch_of_code image (advanced s) (offset+212) _ (by omega) branchPC
      (by rw [codeAt 212 (by omega)];rfl)) (by cases regions <;> rfl) rfl
  rw [show 5+fuel=4+(1+fuel) by omega]
  rw [blockAt]
  have branchEq : execute image (1+fuel) (advanced s) regions=
      (execute image fuel (round s) regions).charge 1 := by
    simpa only [Nat.add_comm,show instructionCycles (.base (.BNE .x21 .x0 (-16)))=1 from rfl,round] using branchAt
  rw [branchEq,charge_add]

def Access (image : Image) (regions : Option MemoryRegions) (u : Word) (count : Nat) : Prop :=
  ∀i<count,MemoryCopy.allows regions image (u+BitVec.ofNat 64 (8*i)) false=true ∧
    accessValid (u+BitVec.ofNat 64 (8*i)) 8=true

theorem loop_at (image : Image) (offset : Nat) (bounded : offset+251<2^40)
    (codeAt : ∀j<251,image.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (count : Nat) (countBound : count<2^64)
    (s : State) (counter : s.getReg .x21=BitVec.ofNat 64 count)
    (pc : s.pc=loopPC offset count) (access : Access image regions (s.getReg .x18) count) (fuel : Nat) :
    execute image (5*count+fuel) s regions=(execute image fuel (run count s) regions).charge (5*count) := by
  induction count generalizing s with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,run_zero] using (charge_zero (execute image fuel s regions)).symm
  | succ count ih =>
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*(offset+208)) := by
      simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    have nextAccess : Access image regions ((round s).getReg .x18) count := by
      intro i hi
      rw [(round_pointers s).1,Digit32Loop.address_next]
      exact access (i+1) (by omega)
    have recur := ih (by omega) (round s) (round_counter s count counter)
      (round_pc s offset count (by omega) counter startPC) nextAccess
    have first := access 0 (by omega)
    simp only [Nat.mul_zero,BitVec.add_zero] at first
    rw [show 5*(count+1)+fuel=5+(5*count+fuel) by omega,
      round_at image offset bounded codeAt s startPC _ regions first.1 first.2,recur,charge_add]
    simp only [run_succ,Nat.mul_succ,Nat.add_comm]

theorem run_register (count : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x12,.x18,.x21]) :
    (run count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => rw [run_succ,ih,round_register s r apart]

theorem run_pointer (count : Nat) (s : State) :
    (run count s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*count) := by
  induction count generalizing s with
  | zero => simp only [run_zero,Nat.mul_zero,BitVec.add_zero]
  | succ count ih => rw [run_succ,ih,(round_pointers s).1,Digit32Loop.address_next]

theorem run_counter (count : Nat) (s : State) (counter : s.getReg .x21=BitVec.ofNat 64 count) :
    (run count s).getReg .x21=0 := by
  induction count generalizing s with
  | zero => exact counter
  | succ count ih => rw [run_succ];exact ih (round s) (round_counter s count counter)

theorem run_pc (offset count : Nat) (bound : count<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=loopPC offset count) :
    (run count s).pc=BitVec.ofNat 64 (4096+4*(offset+213)) := by
  induction count generalizing s with
  | zero => exact pc
  | succ count ih =>
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*(offset+208)) := by
      simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    rw [run_succ]
    exact ih (by omega) (round s) (round_counter s count counter)
      (round_pc s offset count (by omega) counter startPC)

theorem run_memory (count : Nat) (s : State) : (run count s).mem=s.mem := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => rw [run_succ,ih,round_memory]

theorem run_aggregate (count : Nat) (s : State) :
    (run count s).getReg .x12=(s.readWords (s.getReg .x18) count).foldl (· ||| ·) (s.getReg .x12) := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [run_succ,ih,(round_pointers s).1,round_aggregate]
    rw [readWords_of_mem_eq _ _ (round_memory s)]
    rw [MachineState.readWords_succ,List.foldl_cons]

theorem fold_zero (ws : List Word) (initial : Word) :
    ws.foldl (· ||| ·) initial=0 ↔ initial=0 ∧ Digit32.value ws=0 := by
  induction ws generalizing initial with
  | nil => simp [Digit32.value]
  | cons w ws ih =>
    have wordZero : w.toNat=0 ↔ w=0 := by
      constructor
      · intro h
        exact BitVec.eq_of_toNat_eq (show w.toNat=(0 : Word).toNat from h)
      · intro h;rw [h];rfl
    have orZero : initial ||| w=0 ↔ initial=0 ∧ w=0 := BitVec.or_eq_zero_iff
    rw [List.foldl_cons,ih,orZero]
    simp only [Digit32.value,Nat.add_eq_zero,Nat.mul_eq_zero,show Digit32.base≠0 by decide,false_or,wordZero]
    tauto

theorem run_zero_iff (count : Nat) (s : State) (initial : s.getReg .x12=0) :
    (run count s).getReg .x12=0 ↔ Digit32.value (s.readWords (s.getReg .x18) count)=0 := by
  rw [run_aggregate,fold_zero,initial]
  simp

end HermiteSVP.Lll.Digit32FloorOr
