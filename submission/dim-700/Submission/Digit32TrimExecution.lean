import Submission.Digit32Trim
import Submission.StraightExecution
import Submission.FixedMemorySafety

namespace HermiteSVP.Lll.Digit32Trim
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution MachineData
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def atPC (start i : Nat) : Word := BitVec.ofNat 64 (4096+4*(start+i))

theorem pc_add (start i j : Nat) : atPC start i+BitVec.ofNat 64 (4*j)=atPC start (i+j) := by
  have eq : 4096+4*(start+i)+4*j=4096+4*(start+(i+j)) := by omega
  simpa [atPC,BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq

theorem pc_four (start i : Nat) : atPC start i+4=atPC start (i+1) := pc_add start i 1

private theorem bne_pc (s : State) (r1 r2 : Reg) (d : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 d)).pc=
      if s.getReg r1 != s.getReg r2 then s.pc+signExtend13 d else s.pc+4 := by
  simp only [execInstrBr];split <;> rfl
private theorem beq_pc (s : State) (r1 r2 : Reg) (d : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 d)).pc=
      if s.getReg r1 == s.getReg r2 then s.pc+signExtend13 d else s.pc+4 := by
  simp only [execInstrBr];split <;> rfl

theorem load_pc (s : State) : (load s).pc=s.pc+4 := rfl
theorem one_pc (s : State) : (one s).pc=s.pc+4 := rfl

theorem nonzero_pc (s : State) (start : Nat) (pc : s.pc=atPC start 0)
    (value : s.getMem (s.getReg .x20)≠0) : (nonzero s).pc=atPC start 7 := by
  rw [nonzero,bne_pc,load_value]
  have flag : (s.getMem (s.getReg .x20) != (0 : Word))=true := bne_iff_ne.mpr value
  change (if s.getMem (s.getReg .x20) != (0 : Word) then (load s).pc+signExtend13 24 else (load s).pc+4)=_
  rw [flag,load_pc,pc,pc_four]
  exact pc_add start 1 6

theorem fall_pc (s : State) (start : Nat) (pc : s.pc=atPC start 0)
    (value : s.getMem (s.getReg .x20)=0) : (nonzero s).pc=atPC start 2 := by
  rw [nonzero,bne_pc,load_value,value]
  change (load s).pc+4=_
  rw [load_pc,pc,pc_four,pc_four]

theorem zero_pc (s : State) (start : Nat) (pc : s.pc=atPC start 0)
    (value : s.getMem (s.getReg .x20)=0) (last : s.getReg .x31=1) :
    (zero s).pc=atPC start 7 := by
  rw [zero,beq_pc]
  have count : (one (nonzero s)).getReg .x31=s.getReg .x31 :=
    nonzero_register s .x31 (by decide)
  have oneReg : (one (nonzero s)).getReg .x3=1 := rfl
  rw [count,oneReg,last]
  change (one (nonzero s)).pc+signExtend13 16=_
  rw [one_pc,fall_pc s start pc value,pc_four]
  exact pc_add start 3 4

theorem continue_pc (s : State) (start : Nat) (pc : s.pc=atPC start 0)
    (value : s.getMem (s.getReg .x20)=0) (more : s.getReg .x31≠1) :
    (zero s).pc=atPC start 4 := by
  rw [zero,beq_pc]
  have count : (one (nonzero s)).getReg .x31=s.getReg .x31 :=
    nonzero_register s .x31 (by decide)
  have oneReg : (one (nonzero s)).getReg .x3=1 := rfl
  rw [count,oneReg]
  have flag : ((s.getReg .x31)==(1 : Word))=false := beq_eq_false_iff_ne.mpr more
  rw [flag]
  change (one (nonzero s)).pc+4=_
  rw [one_pc,fall_pc s start pc value,pc_four,pc_four]

theorem moves_pc (s : State) : (runBlock moveBlock s).pc=s.pc+8 := by
  simp [moveBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem discard_pc (s : State) (start : Nat) (pc : s.pc=atPC start 0)
    (value : s.getMem (s.getReg .x20)=0) (more : s.getReg .x31≠1) :
    (discard s).pc=atPC start 0 := by
  change (runBlock moveBlock (zero s)).pc+signExtend21 (-24)=_
  rw [moves_pc,continue_pc s start pc value more]
  have h : atPC start 4+8=atPC start 6 := pc_add start 4 2
  rw [h]
  change atPC start 6+(-24 : Word)=_
  have h : atPC start 0+24=atPC start 6 := pc_add start 0 6
  rw [←h,BitVec.add_assoc,show (24 : Word)+(-24 : Word)=0#64 by decide,BitVec.add_zero]

private theorem single_at (outer : Image) (start i : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?) (instr : Instr)
    (decode : (image.code[i]?).bind decodeInstruction=some (.base instr)) (inside : i<13)
    (s : State) (pc : s.pc=atPC start i) (fuel : Nat) (regions : Option MemoryRegions)
    (allowed : instructionMemoryAllowed regions outer s (.base instr)=true)
    (ordinary : ordinaryStep s (.base instr)=some (execInstrBr s instr)) :
    execute outer (1+fuel) s regions=(execute outer fuel (execInstrBr s instr) regions).charge (instructionCycles (.base instr)) := by
  simpa only [Nat.add_comm] using ordinary_step outer s fuel regions instr
    (fetch_of_code outer s (start+i) _ (by omega) pc (by rw [codeAt i inside];exact decode)) allowed ordinary

theorem load_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (s : State) (pc : s.pc=atPC start 0) (fuel : Nat) (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions outer (s.getReg .x20) false=true)
    (aligned : accessValid (s.getReg .x20) 8=true) :
    execute outer (1+fuel) s regions=(execute outer fuel (load s) regions).charge 1 := by
  apply single_at outer start 0 bounded codeAt (.LD .x2 .x20 0) rfl (by decide) s pc fuel regions
  · have h : MemoryCopy.allows regions outer (s.getReg .x20+signExtend12 0) false=true := by simpa [signExtend12] using permit
    cases regions <;> exact h
  · change (if accessValid (s.getReg .x20+signExtend12 0) 8 then some _ else none)=_
    simpa [signExtend12,aligned]

theorem nonzero_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (s : State) (pc : s.pc=atPC start 0) (fuel : Nat) (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions outer (s.getReg .x20) false=true)
    (aligned : accessValid (s.getReg .x20) 8=true) :
    execute outer (2+fuel) s regions=(execute outer fuel (nonzero s) regions).charge 2 := by
  have lpc : (load s).pc=atPC start 1 := by rw [load_pc,pc,pc_four]
  have h := single_at outer start 1 bounded codeAt (.BNE .x2 .x0 24) rfl (by decide)
    (load s) lpc fuel regions (by cases regions <;> rfl) rfl
  rw [show 2+fuel=1+(1+fuel) by omega,load_at outer start bounded codeAt s pc _ regions permit aligned,h,charge_add]
  rfl

theorem zero_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (s : State) (pc : s.pc=atPC start 0) (value : s.getMem (s.getReg .x20)=0)
    (fuel : Nat) (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions outer (s.getReg .x20) false=true)
    (aligned : accessValid (s.getReg .x20) 8=true) :
    execute outer (4+fuel) s regions=(execute outer fuel (zero s) regions).charge 4 := by
  have opc : (one (nonzero s)).pc=atPC start 3 := by rw [one_pc,fall_pc s start pc value,pc_four]
  have h1 (f : Nat) := single_at outer start 2 bounded codeAt (.ADDI .x3 .x0 1) rfl (by decide)
    (nonzero s) (fall_pc s start pc value) f regions (by cases regions <;> rfl) rfl
  have h2 := single_at outer start 3 bounded codeAt (.BEQ .x31 .x3 16) rfl (by decide)
    (one (nonzero s)) opc fuel regions (by cases regions <;> rfl) rfl
  rw [show 4+fuel=2+(1+(1+fuel)) by omega,nonzero_at outer start bounded codeAt s pc _ regions permit aligned,h1]
  change ((execute outer (1+fuel) (one (nonzero s)) regions).charge 1).charge 2=_
  rw [h2,charge_add,charge_add]
  rfl

theorem discard_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (s : State) (pc : s.pc=atPC start 0) (value : s.getMem (s.getReg .x20)=0)
    (more : s.getReg .x31≠1) (fuel : Nat) (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions outer (s.getReg .x20) false=true)
    (aligned : accessValid (s.getReg .x20) 8=true) :
    execute outer (7+fuel) s regions=(execute outer fuel (discard s) regions).charge 7 := by
  have movesAt : execute outer (2+(1+fuel)) (zero s) regions=
      (execute outer (1+fuel) (runBlock moveBlock (zero s)) regions).charge 2 := by
    apply registerBlock_at moveBlock (by simp [moveBlock,pureRegister]) outer (start+4)
      (by change start+4+2<2^40;omega)
    · intro j hj
      change j<2 at hj
      rw [show start+4+j=start+(4+j) by omega,codeAt (4+j) (by omega)]
      interval_cases j <;> rfl
    · exact continue_pc s start pc value more
  have mpc : (runBlock moveBlock (zero s)).pc=atPC start 6 := by
    rw [moves_pc,continue_pc s start pc value more]
    exact pc_add start 4 2
  have jumpAt := single_at outer start 6 bounded codeAt (.JAL .x0 (-24)) rfl (by decide)
    (runBlock moveBlock (zero s)) mpc fuel regions (by cases regions <;> rfl) rfl
  rw [show 7+fuel=4+(2+(1+fuel)) by omega,zero_at outer start bounded codeAt s pc value _ regions permit aligned,movesAt,jumpAt,charge_add,charge_add]
  rfl

end HermiteSVP.Lll.Digit32Trim
