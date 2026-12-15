import Submission.ControlLoop64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.ControlLoop64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellControl64

theorem loadIndex_pc (index : Nat) (s : State) : (loadIndex index s).pc=s.pc+4 := rfl
theorem loadBound_pc (index bound : Nat) (s : State) : (loadBound index bound s).pc=s.pc+8 := by
  change s.pc+4+4=s.pc+8
  bv_omega

private theorem bltu_pc (s : State) (rs rt : Reg) (off : BitVec 13) :
    (execInstrBr s (.BLTU rs rt off)).pc=
      if (s.getReg rs).toNat<(s.getReg rt).toNat then s.pc+signExtend13 off else s.pc+4 := by
  simp only [execInstrBr,BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> rfl

theorem header_pc (index bound heap current limit head : Nat) (s : State)
    (indexSmall : index<64) (boundSmall : bound<64) (input : Input s heap index bound current limit)
    (currentSmall : current<2^64) (limitSmall : limit<2^64) (pc : s.pc=pcAt head) :
    (header index bound s).pc=pcAt (if current<limit then head+4 else head+3) := by
  have values := loadBound_values index bound heap current limit s indexSmall boundSmall input
  have currentNat : (BitVec.ofNat 64 current).toNat=current := Nat.mod_eq_of_lt currentSmall
  have limitNat : (BitVec.ofNat 64 limit).toNat=limit := Nat.mod_eq_of_lt limitSmall
  rw [header,bltu_pc,values.1,values.2,currentNat,limitNat,loadBound_pc,pc]
  by_cases more : current<limit
  · simp only [more,decide_true,ite_true]
    change pcAt head+8+8=pcAt (head+4)
    rw [show pcAt head+8+8=pcAt head+16 from by bv_omega]
    exact pc_add head 4
  · simp only [more,decide_false,ite_false]
    rw [show pcAt head+8+4=pcAt head+12 from by bv_omega]
    exact pc_add head 3

theorem header_values (index bound heap current limit : Nat) (s : State)
    (indexSmall : index<64) (boundSmall : bound<64) (input : Input s heap index bound current limit) :
    (header index bound s).getReg .x21=BitVec.ofNat 64 current ∧
    (header index bound s).getReg .x22=BitVec.ofNat 64 limit := by
  have values := loadBound_values index bound heap current limit s indexSmall boundSmall input
  exact ⟨((Digit32FloorEntry.bltu_data _ .x21 .x22 8).getReg .x21).trans values.1,
    ((Digit32FloorEntry.bltu_data _ .x21 .x22 8).getReg .x22).trans values.2⟩

theorem header_input {s : State} {heap index bound current limit : Nat}
    (input : Input s heap index bound current limit) :
    Input (header index bound s) heap index bound current limit := by
  refine ⟨(header_register index bound s .x29 (by decide)).trans input.base,?_,?_⟩
  · exact (congrArg (fun mem => mem (slotAddress heap index)) (header_memory index bound s)).trans input.indexValue
  · exact (congrArg (fun mem => mem (slotAddress heap bound)) (header_memory index bound s)).trans input.boundValue

theorem increment_pc (index : Nat) (s : State) : (increment index s).pc=s.pc+12 := by
  exact block_pc (tailBlock index)
    (by intro i member;simp only [tailBlock,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl <;> intro state <;> rfl) s

theorem tail_pc {image : Image} {head tailStart index bound : Nat} {exitOffset backOffset : BitVec 21}
    (code : Code image head tailStart index bound exitOffset backOffset) (s : State)
    (pc : s.pc=pcAt tailStart) : (tail index backOffset s).pc=pcAt head := by
  change (increment index s).pc+signExtend21 backOffset=_
  rw [increment_pc,pc,show pcAt tailStart+12=pcAt (tailStart+3) from pc_add tailStart 3,code.backTarget]

theorem terminal_pc {image : Image} {head tailStart index bound heap current limit : Nat}
    {exitOffset backOffset : BitVec 21} (code : Code image head tailStart index bound exitOffset backOffset)
    (s : State) (input : Input s heap index bound current limit)
    (currentSmall : current<2^64) (limitSmall : limit<2^64) (done : ¬current<limit)
    (pc : s.pc=pcAt head) : (terminal index bound exitOffset s).pc=pcAt (tailStart+4) := by
  change (header index bound s).pc+signExtend21 exitOffset=_
  rw [header_pc index bound heap current limit head s code.indexSmall code.boundSmall input currentSmall limitSmall pc,
    ite_eq_right done,code.exitTarget]

theorem instruction_at (image : Image) (regions : Option MemoryRegions) (index : Nat) (small : index<2^40)
    (instr : Instr) (decoded : (image.code[index]?).bind decodeInstruction=some (.base instr))
    (cost : instructionCycles (.base instr)=1) (s : State) (pc : s.pc=pcAt index)
    (allowed : instructionMemoryAllowed regions image s (.base instr)=true)
    (ordinary : ordinaryStep s (.base instr)=some (execInstrBr s instr)) :
    Cps image regions s (execInstrBr s instr) 1 1 := by
  have found := fetch_of_code image s index (.base instr) small pc decoded
  intro fuel
  rw [Nat.add_comm 1 fuel]
  simpa only [cost] using ordinary_step image s fuel regions instr found allowed ordinary

theorem header_at {image : Image} {regions : Option MemoryRegions}
    {head tailStart index bound heap : Nat} {exitOffset backOffset : BitVec 21}
    (code : Code image head tailStart index bound exitOffset backOffset)
    (ports : Ports image regions heap index bound) (s : State)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (pc : s.pc=pcAt head) :
    Cps image regions s (header index bound s) 3 3 := by
  have initialAccess : Digit32FloorEntry.Read image regions (s.getReg .x29+signExtend12 (immediate index)) := by
    rw [slot_address s heap index base code.indexSmall]
    exact ports.indexRead
  have safeIndex := Digit32FloorEntry.load_ok image regions s .x21 .x29 (immediate index) initialAccess
  have first := instruction_at image regions head (by have := code.ordered;have := code.small;omega)
    (.LD .x21 .x29 (immediate index)) code.loadIndex rfl s pc safeIndex.1 safeIndex.2
  have secondBase : (loadIndex index s).getReg .x29=BitVec.ofNat 64 heap :=
    (loadIndex_register index s .x29 (by decide)).trans base
  have secondAccess : Digit32FloorEntry.Read image regions
      ((loadIndex index s).getReg .x29+signExtend12 (immediate bound)) := by
    rw [slot_address _ heap bound secondBase code.boundSmall]
    exact ports.boundRead
  have safeBound := Digit32FloorEntry.load_ok image regions (loadIndex index s) .x22 .x29 (immediate bound) secondAccess
  have secondPc : (loadIndex index s).pc=pcAt (head+1) := by
    rw [loadIndex_pc,pc]
    exact pc_add head 1
  have second := instruction_at image regions (head+1) (by have := code.ordered;have := code.small;omega)
    (.LD .x22 .x29 (immediate bound)) code.loadBound rfl _ secondPc safeBound.1 safeBound.2
  have thirdPc : (loadBound index bound s).pc=pcAt (head+2) := by
    rw [loadBound_pc,pc]
    exact pc_add head 2
  have third := instruction_at image regions (head+2) (by have := code.ordered;have := code.small;omega)
    (.BLTU .x21 .x22 8) code.branch rfl _ thirdPc (by cases regions <;> rfl) (by rfl)
  exact (first.trans second).trans third

theorem terminal_at {image : Image} {regions : Option MemoryRegions}
    {head tailStart index bound heap current limit : Nat} {exitOffset backOffset : BitVec 21}
    (code : Code image head tailStart index bound exitOffset backOffset)
    (ports : Ports image regions heap index bound) (s : State) (input : Input s heap index bound current limit)
    (currentSmall : current<2^64) (limitSmall : limit<2^64) (done : ¬current<limit)
    (pc : s.pc=pcAt head) : Cps image regions s (terminal index bound exitOffset s) 4 4 := by
  have prepared := header_at code ports s input.base pc
  have headerPc : (header index bound s).pc=pcAt (head+3) := by
    rw [header_pc index bound heap current limit head s code.indexSmall code.boundSmall input currentSmall limitSmall pc,
      ite_eq_right done]
  have jumped := instruction_at image regions (head+3) (by have := code.ordered;have := code.small;omega)
    (.JAL .x0 exitOffset) code.exit rfl _ headerPc (by cases regions <;> rfl) (by rfl)
  exact prepared.trans jumped

theorem increment_safe {image : Image} {regions : Option MemoryRegions} {heap index bound : Nat}
    (indexSmall : index<64) (ports : Ports image regions heap index bound) (s : State)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) : Safe image regions (tailBlock index) s := by
  have read : Digit32FloorEntry.Read image regions (s.getReg .x29+signExtend12 (immediate index)) := by
    rw [slot_address s heap index base indexSmall]
    exact ports.indexRead
  have first := Digit32FloorEntry.load_ok image regions s .x21 .x29 (immediate index) read
  have second := FixedMemorySafety.pure_ok image regions (loadIndex index s) (.ADDI .x21 .x21 1) rfl
  let added := execInstrBr (loadIndex index s) (.ADDI .x21 .x21 1)
  have addedBase : added.getReg .x29=BitVec.ofNat 64 heap := by
    change s.getReg .x29=_
    exact base
  have write : Digit32FloorEntry.Write image regions (added.getReg .x29+signExtend12 (immediate index)) := by
    rw [slot_address added heap index addedBase indexSmall]
    exact ports.indexWrite
  have third := Digit32FloorEntry.store_ok image regions added .x29 .x21 (immediate index) write
  exact ⟨first.1,first.2,second.1,second.2,third.1,third.2,True.intro⟩

theorem tail_at {image : Image} {regions : Option MemoryRegions}
    {head tailStart index bound heap : Nat} {exitOffset backOffset : BitVec 21}
    (code : Code image head tailStart index bound exitOffset backOffset)
    (ports : Ports image regions heap index bound) (s : State)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (pc : s.pc=pcAt tailStart) :
    Cps image regions s (tail index backOffset s) 4 4 := by
  have blockRun : Cps image regions s (increment index s) 3 3 := by
    intro fuel
    exact block_at (tailBlock index)
      (by intro i member;simp only [tailBlock,List.mem_cons,List.not_mem_nil,or_false] at member
          rcases member with rfl|rfl|rfl <;> intro state <;> rfl)
      image tailStart (by change tailStart+3<2^40;have := code.small;omega)
      (by intro j hj;change j<3 at hj;interval_cases j
          · exact code.tailLoad
          · exact code.tailAdd
          · exact code.tailStore)
      s pc fuel regions (increment_safe code.indexSmall ports s base)
  have finalPc : (increment index s).pc=pcAt (tailStart+3) := by
    rw [increment_pc,pc]
    exact pc_add tailStart 3
  have jumped := instruction_at image regions (tailStart+3) (by have := code.small;omega)
    (.JAL .x0 backOffset) code.tailJump rfl _ finalPc (by cases regions <;> rfl) (by rfl)
  exact blockRun.trans jumped

end HermiteSVP.Lll.ControlLoop64
