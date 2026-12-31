import Submission.Digit32TrimExecution

namespace HermiteSVP.Lll.Digit32Trim
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution SignedMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private theorem store_ok (outer : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions outer (s.getReg rs+signExtend12 offset) true=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions outer s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem header_safe (outer : Image) (regions : Option MemoryRegions) (s : State)
    (lengthPermit : MemoryCopy.allows regions outer (s.getReg .x19-16) true=true)
    (signPermit : MemoryCopy.allows regions outer (s.getReg .x19-8) true=true)
    (lengthAligned : accessValid (s.getReg .x19-16) 8=true)
    (signAligned : accessValid (s.getReg .x19-8) 8=true) : Safe outer regions headerBlock s := by
  have h0 := store_ok outer regions s .x19 .x31 (-16)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using lengthPermit)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using lengthAligned)
  let s1 := execInstrBr s (.SD .x19 .x31 (-16))
  have h1 := FixedMemorySafety.pure_ok outer regions s1 (.SLTU .x3 .x0 .x2) rfl
  let s2 := execInstrBr s1 (.SLTU .x3 .x0 .x2)
  have h2 := FixedMemorySafety.pure_ok outer regions s2 (.SUB .x3 .x0 .x3) rfl
  let s3 := execInstrBr s2 (.SUB .x3 .x0 .x3)
  have h3 := FixedMemorySafety.pure_ok outer regions s3 (.AND .x28 .x28 .x3) rfl
  let s4 := execInstrBr s3 (.AND .x28 .x28 .x3)
  have pointer : s4.getReg .x19=s.getReg .x19 := rfl
  have h4 := store_ok outer regions s4 .x19 .x28 (-8)
    (by rw [pointer];simpa [signExtend12,BitVec.sub_eq_add_neg] using signPermit)
    (by rw [pointer];simpa [signExtend12,BitVec.sub_eq_add_neg] using signAligned)
  let s5 := execInstrBr s4 (.SD .x19 .x28 (-8))
  have h5 := FixedMemorySafety.pure_ok outer regions s5 (.ADDI .x20 .x19 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,True.intro⟩

theorem header_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=image.code[j]?)
    (s : State) (pc : s.pc=atPC start 7) (fuel : Nat) (regions : Option MemoryRegions)
    (lengthPermit : MemoryCopy.allows regions outer (s.getReg .x19-16) true=true)
    (signPermit : MemoryCopy.allows regions outer (s.getReg .x19-8) true=true)
    (lengthAligned : accessValid (s.getReg .x19-16) 8=true)
    (signAligned : accessValid (s.getReg .x19-8) 8=true) :
    execute outer (6+fuel) s regions=(execute outer fuel (header s) regions).charge 6 := by
  apply block_at headerBlock (by intro i h;simp [headerBlock] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> intro t <;> rfl)
    outer (start+7) (by change start+7+6<2^40;omega)
  · intro j hj
    change j<6 at hj
    rw [show start+7+j=start+(7+j) by omega,codeAt (7+j) (by omega)]
    interval_cases j <;> rfl
  · exact pc
  · exact header_safe outer regions s lengthPermit signPermit lengthAligned signAligned

theorem frame_of_headers (s t : State) (base len sign address : Word)
    (effect : t.mem=((s.setMem (base-16) len).setMem (base-8) sign).mem)
    (apartLength : address≠base-16) (apartSign : address≠base-8) : t.getMem address=s.getMem address := by
  have eq := congrArg (fun m => m address) effect
  change t.getMem address=((s.setMem (base-16) len).setMem (base-8) sign).getMem address at eq
  rw [eq,MachineState.getMem_setMem_ne apartSign,MachineState.getMem_setMem_ne apartLength]

theorem header_frame (s : State) (address : Word)
    (apartLength : address≠s.getReg .x19-16) (apartSign : address≠s.getReg .x19-8) :
    (header s).getMem address=s.getMem address :=
  frame_of_headers s (header s) (s.getReg .x19) (s.getReg .x31)
    (signWord (s.getReg .x2) (s.getReg .x28)) address (header_memory s) apartLength apartSign

theorem header_digits (s : State) (count : Nat)
    (apartLength : ∀ i<count,s.getReg .x19+BitVec.ofNat 64 (8*i)≠s.getReg .x19-16)
    (apartSign : ∀ i<count,s.getReg .x19+BitVec.ofNat 64 (8*i)≠s.getReg .x19-8) :
    (header s).readWords (s.getReg .x19) count=s.readWords (s.getReg .x19) count :=
  readWords_of_frame (header s) s (s.getReg .x19) count (fun i hi => header_frame s _ (apartLength i hi) (apartSign i hi))

theorem headers_apart (base : Word) : base-16≠base-8 := by
  intro same
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg] at same
  have equal := (BitVec.add_right_inj base).1 same
  exact (show (-16 : Word)≠-8 by decide) equal

theorem header_readbacks (s t : State) (base len sign : Word)
    (effect : t.mem=((s.setMem (base-16) len).setMem (base-8) sign).mem) :
    t.getMem (base-16)=len ∧ t.getMem (base-8)=sign := by
  constructor
  · have h := congrArg (fun m => m (base-16)) effect
    change t.getMem (base-16)=((s.setMem (base-16) len).setMem (base-8) sign).getMem (base-16) at h
    rw [h,MachineState.getMem_setMem_ne (headers_apart base),MachineState.getMem_setMem_eq]
  · have h := congrArg (fun m => m (base-8)) effect
    change t.getMem (base-8)=((s.setMem (base-16) len).setMem (base-8) sign).getMem (base-8) at h
    rw [h,MachineState.getMem_setMem_eq]

theorem header_fields (s : State) :
    (header s).getMem (s.getReg .x19-16)=s.getReg .x31 ∧
    (header s).getMem (s.getReg .x19-8)=signWord (s.getReg .x2) (s.getReg .x28) :=
  header_readbacks s (header s) (s.getReg .x19) (s.getReg .x31)
    (signWord (s.getReg .x2) (s.getReg .x28)) (header_memory s)

end HermiteSVP.Lll.Digit32Trim
