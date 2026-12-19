import Submission.Digit32MultiplyRow

namespace HermiteSVP.Lll.Digit32MultiplyRow
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private theorem load_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

private theorem store_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem setup_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (s.getReg .x24) false=true)
    (aligned : accessValid (s.getReg .x24) 8=true) : Safe image regions setupBlock s := by
  have h0 := load_ok image regions s .x10 .x24 0 (by simpa [signExtend12] using permit)
    (by simpa [signExtend12] using aligned)
  let s1 := execInstrBr s (.LD .x10 .x24 0)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADDI .x11 .x0 0) rfl
  let s2 := execInstrBr s1 (.ADDI .x11 .x0 0)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADDI .x18 .x25 0) rfl
  let s3 := execInstrBr s2 (.ADDI .x18 .x25 0)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADDI .x20 .x27 0) rfl
  let s4 := execInstrBr s3 (.ADDI .x20 .x27 0)
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.ADDI .x26 .x23 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩

theorem setup_at (image : Image) (offset : Nat) (bounded : offset+53<2^40)
    (codeAt : ∀j<53,image.code[offset+j]?=Digit32FullMultiply.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+17))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions image (s.getReg .x24) false=true)
    (aligned : accessValid (s.getReg .x24) 8=true) :
    execute image (5+fuel) s regions=(execute image fuel (setup s) regions).charge 5 := by
  apply block_at setupBlock (by intro i h;simp [setupBlock] at h;rcases h with rfl|rfl|rfl|rfl|rfl <;> intro t <;> rfl)
    image (offset+17) (by change offset+17+5<2^40;omega)
  · intro j hj
    change j<5 at hj
    rw [show offset+17+j=offset+(17+j) by omega,codeAt (17+j) (by omega)]
    interval_cases j <;> rfl
  · exact pc
  · exact setup_safe image regions s permit aligned

theorem advance_pc (s : State) : (advance s).pc=s.pc+16 := by
  simp [advance,tailBlock,runBlock,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem advance_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (aligned : accessValid (s.getReg .x20) 8=true) : Safe image regions tailBlock s := by
  have h0 := store_ok image regions s .x20 .x11 0 (by simpa [signExtend12] using permit)
    (by simpa [signExtend12] using aligned)
  let s1 := execInstrBr s (.SD .x20 .x11 0)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADDI .x24 .x24 8) rfl
  let s2 := execInstrBr s1 (.ADDI .x24 .x24 8)
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADDI .x27 .x27 8) rfl
  let s3 := execInstrBr s2 (.ADDI .x27 .x27 8)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADDI .x22 .x22 (-1)) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,True.intro⟩

theorem finish_at (image : Image) (offset : Nat) (bounded : offset+53<2^40)
    (codeAt : ∀j<53,image.code[offset+j]?=Digit32FullMultiply.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+35))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (permit : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (aligned : accessValid (s.getReg .x20) 8=true) :
    execute image (5+fuel) s regions=(execute image fuel (finish s) regions).charge 5 := by
  have blockAt : execute image (4+(1+fuel)) s regions=
      (execute image (1+fuel) (advance s) regions).charge 4 := by
    apply block_at tailBlock (by intro i h;simp [tailBlock] at h;rcases h with rfl|rfl|rfl|rfl <;> intro t <;> rfl)
      image (offset+35) (by change offset+35+4<2^40;omega)
    · intro j hj
      change j<4 at hj
      rw [show offset+35+j=offset+(35+j) by omega,codeAt (35+j) (by omega)]
      interval_cases j <;> rfl
    · exact pc
    · exact advance_safe image regions s permit aligned
  have branchPC : (advance s).pc=BitVec.ofNat 64 (4096+4*(offset+39)) := by
    rw [advance_pc,pc]
    have eq : 4096+4*(offset+35)+16=4096+4*(offset+39) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have branchAt := ordinary_step image (advance s) fuel regions (.BNE .x22 .x0 (-88))
    (fetch_of_code image (advance s) (offset+39) _ (by omega) branchPC
      (by rw [codeAt 39 (by omega)];rfl)) (by cases regions <;> rfl) rfl
  rw [show 5+fuel=4+(1+fuel) by omega,blockAt]
  have branchEq : execute image (1+fuel) (advance s) regions=
      (execute image fuel (finish s) regions).charge 1 := by
    simpa only [Nat.add_comm,show instructionCycles (.base (.BNE .x22 .x0 (-88)))=1 from rfl,finish] using branchAt
  rw [branchEq,charge_add]

theorem row_at (image : Image) (offset : Nat) (bounded : offset+53<2^40)
    (codeAt : ∀j<53,image.code[offset+j]?=Digit32FullMultiply.image.code[j]?)
    (s : State) (count : Nat) (positive : 0<count) (countBound : count<2^64)
    (counter : s.getReg .x23=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+17))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (loadA : MemoryCopy.allows regions image (s.getReg .x24) false=true)
    (alignA : accessValid (s.getReg .x24) 8=true)
    (access : Digit32Loop.Access image regions (s.getReg .x25) (s.getReg .x27) count)
    (storeCarry : MemoryCopy.allows regions image (s.getReg .x27+BitVec.ofNat 64 (8*count)) true=true)
    (alignCarry : accessValid (s.getReg .x27+BitVec.ofNat 64 (8*count)) 8=true) :
    execute image (13*count+10+fuel) s regions=
      (execute image fuel (row count s) regions).charge (14*count+10) := by
  have inputs := setup_inputs s
  have nextCounter : (setup s).getReg .x26=BitVec.ofNat 64 count := inputs.2.2.2.2.trans counter
  have nextPC : (setup s).pc=BitVec.ofNat 64 (4096+4*(offset+22)) := by
    rw [setup_pc,pc]
    have eq : 4096+4*(offset+17)+20=4096+4*(offset+22) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  have nextAccess : Digit32Loop.Access image regions ((setup s).getReg .x18) ((setup s).getReg .x20) count := by
    rw [inputs.2.2.1,inputs.2.2.2.1]
    exact access
  have corePC : (core count s).pc=BitVec.ofNat 64 (4096+4*(offset+35)) := by
    have h := Digit32Loop.repeat_pc .mac (offset+22) count countBound (setup s) nextCounter
      (by simpa only [Digit32Loop.loopPC,show count≠0 by omega,ite_false] using nextPC)
    simpa only [core,Digit32Loop.Kind.steps,show offset+22+9+4=offset+35 by omega] using h
  have first := setup_at image offset bounded codeAt s pc (13*count+5+fuel) regions loadA alignA
  have middle := Digit32Loop.mac_loop_at image offset bounded codeAt (setup s) count positive countBound
    nextCounter nextPC (5+fuel) regions nextAccess
  have last := finish_at image offset bounded codeAt (core count s) corePC fuel regions
    (by rw [core_pointer];exact storeCarry) (by rw [core_pointer];exact alignCarry)
  rw [show 13*count+10+fuel=5+(13*count+(5+fuel)) by omega]
  rw [show 13*count+(5+fuel)=13*count+5+fuel by omega,first]
  rw [show 13*count+5+fuel=13*count+(5+fuel) by omega,middle]
  change ((execute image (5+fuel) (core count s) regions).charge (14*count)).charge 5=_
  rw [last,charge_add,charge_add]
  change (execute image fuel (row count s) regions).charge (5+(14*count+5))=_
  congr 1 <;> omega

end HermiteSVP.Lll.Digit32MultiplyRow
