import Submission.Digit32FloorBody

namespace HermiteSVP.Lll.Digit32Floor
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory Digit32MemorySplice
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem quotient_pointer {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    Post.quotient (coreState n m s)=Digit32FloorGeometry.q heap := by
  rw [Post.quotient,show (80 : Word)=BitVec.ofNat 64 (8*10) from rfl,core_control_address input 10,
    core_control input (by decide) (by decide),out.qHeader]

theorem remainder_pointer {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    Post.remainder (coreState n m s)=Digit32FloorGeometry.u heap := by
  rw [Post.remainder,show (64 : Word)=BitVec.ofNat 64 (8*8) from rfl,core_control_address input 8,
    core_control input (by decide) (by decide),out.uHeader]

theorem post_input {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative) :
    Post.Input (coreState n m s) m (n-m+1) n a d negative := by
  have positiveD : 0<d := lt_of_lt_of_le (pow_pos (by decide) _) input.dLeading
  refine ⟨input.positive,by omega,by have p:=input.positive;have h:=input.ordered;omega,
    by have h:=input.capacity;omega,?_,?_,?_,?_,?_,?_,positiveD,input.aFits,?_,?_,?_,?_⟩
  · rw [show (32 : Word)=BitVec.ofNat 64 (8*4) from rfl,core_control_address input 4,
      core_control input (by decide) (by decide),out.mHeader]
  · rw [show (88 : Word)=BitVec.ofNat 64 (8*11) from rfl,core_control_address input 11,core_count input]
  · rw [show (40 : Word)=BitVec.ofNat 64 (8*5) from rfl,core_control_address input 5,
      core_control input (by decide) (by decide),out.signHeader]
  · rw [quotient_pointer input out];exact (core_quotient input).1
  · rw [quotient_pointer input out];exact (core_quotient input).2
  · rw [remainder_pointer input out];exact core_remainder_zero input
  · rw [output_pointer input out];exact out.room
  · rw [output_pointer input out];exact out.space
  · rw [output_pointer input out,quotient_pointer input out]
    intro i hi j hj
    exact (Digit32FloorGeometry.outside_q input.fits out.outside
      (by have h:=input.capacity;have p:=input.positive;have ord:=input.ordered;omega)
      (by have p:=input.positive;have ord:=input.ordered;omega)).symm
  · rw [show (16 : Word)=BitVec.ofNat 64 (8*2) from rfl,core_control_address input 2,output_pointer input out]
    intro i hi
    exact Digit32FloorGeometry.outside_control input.fits out.outside (by decide)
      (by have p:=input.positive;have ord:=input.ordered;omega)

structure Ports (whole : Image) (regions : Option MemoryRegions) (s : State) (heap n m : Nat) (output : Word) : Prop where
  workspace : Digit32FloorGeometry.Access whole regions heap
  sourceA : ∀i<n,Post.Read whole regions (s.getReg .x18+BitVec.ofNat 64 (8*i))
  sourceD : ∀i<m,Post.Read whole regions (Middle.divisorSource s+BitVec.ofNat 64 (8*i))
  outputRead : ∀i<n,Post.Read whole regions (output+BitVec.ofNat 64 (8*i))
  outputWrite : ∀i<n,Post.Write whole regions (output+BitVec.ofNat 64 (8*i))
  lengthWrite : Post.Write whole regions (output-16)
  signWrite : Post.Write whole regions (output-8)

theorem middle_ports {whole : Image} {regions : Option MemoryRegions} {s : State} {heap n m a d : Nat} {output : Word}
    (input : Middle.ValueInput s heap n m a d) (ports : Ports whole regions s heap n m output) :
    Middle.Ports whole regions s n m := by
  have capacity:=input.capacity
  have positive:=input.positive
  have ordered:=input.ordered
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    dsimp only [Digit32ShiftMemory.Loop.Kind.offset]
    have read:=ports.sourceA i hi
    have write:=ports.workspace (128+8*i) (by unfold Digit32FloorGeometry.bytes;omega) (by omega)
    rw [input.workspace.numerator]
    have address : Digit32FloorGeometry.u heap+BitVec.ofNat 64 (8*i)=Digit32FloorGeometry.address heap (128+8*i) := Digit32FloorGeometry.offset_at heap 128 i
    rw [address]
    exact ⟨read.1,write.2.1,read.2,write.2.2⟩
  · rw [Middle.uState_end n m s input.registers,input.u24]
    change Middle.Write whole regions (atOffset (Digit32FloorGeometry.u heap) n)
    rw [Digit32FloorGeometry.u,Digit32FloorGeometry.offset_at]
    have write:=ports.workspace (128+8*n) (by unfold Digit32FloorGeometry.bytes;omega) (by omega)
    exact ⟨write.2.1,write.2.2⟩
  · rw [Middle.uState_register n s .x17 (by simp),input.control8]
    have read:=Digit32FloorGeometry.control_access ports.workspace (show 1<16 by decide)
    exact ⟨read.1,read.2.2⟩
  · rw [input.divisor_pointer,Middle.vInitial_out,input.workspace.divisor]
    intro i hi
    dsimp only [Digit32ShiftMemory.Loop.Kind.offset]
    have read:=ports.sourceD i hi
    have write:=ports.workspace (144179336+8*i) (by unfold Digit32FloorGeometry.bytes;omega) (by omega)
    have address : Digit32FloorGeometry.v heap+BitVec.ofNat 64 (8*i)=Digit32FloorGeometry.address heap (144179336+8*i) := Digit32FloorGeometry.offset_at heap 144179336 i
    rw [address]
    exact ⟨read.1,write.2.1,read.2,write.2.2⟩
  · rw [Middle.vState_register n m s .x17 (by simp),input.workspace.control_address]
    have write:=Digit32FloorGeometry.control_access ports.workspace (show 11<16 by decide)
    exact ⟨write.2.1,write.2.2⟩
  · rw [Middle.qInitial_out,input.workspace.quotient]
    intro i hi
    change Post.Write whole regions (atOffset (Digit32FloorGeometry.q heap) i)
    rw [Digit32FloorGeometry.q,Digit32FloorGeometry.offset_at]
    have write:=ports.workspace (288358536+8*i) (by unfold Digit32FloorGeometry.bytes;omega) (by omega)
    exact ⟨write.2.1,write.2.2⟩

theorem post_ports {whole : Image} {regions : Option MemoryRegions} {s : State} {heap n m a d : Nat} {output : Word} {negative : Bool}
    (input : Middle.ValueInput s heap n m a d) (out : OutputInput s heap n m output negative)
    (ports : Ports whole regions s heap n m output) :
    Post.Ports whole regions (coreState n m s) m (n-m+1) n := by
  have capacity:=input.capacity
  have positive:=input.positive
  have ordered:=input.ordered
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j member
    have jBound : j+8≤Digit32FloorGeometry.bytes := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have aligned : j%8=0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [core_register n m s .x17 (by simp),input.workspace.base]
    change Post.Read whole regions (BitVec.ofNat 64 heap+BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    have read:=ports.workspace j jBound aligned
    exact ⟨read.1,read.2.2⟩
  · rw [remainder_pointer input out]
    intro i hi
    change Post.Read whole regions (atOffset (Digit32FloorGeometry.u heap) i)
    rw [Digit32FloorGeometry.u,Digit32FloorGeometry.offset_at]
    have read:=ports.workspace (128+8*i) (by unfold Digit32FloorGeometry.bytes;omega) (by omega)
    exact ⟨read.1,read.2.2⟩
  · rw [quotient_pointer input out]
    intro i hi
    change Post.Read whole regions (atOffset (Digit32FloorGeometry.q heap) i)
    rw [Digit32FloorGeometry.q,Digit32FloorGeometry.offset_at]
    have read:=ports.workspace (288358536+8*i) (by unfold Digit32FloorGeometry.bytes;omega) (by omega)
    exact ⟨read.1,read.2.2⟩
  · rw [output_pointer input out];exact ports.outputRead
  · rw [output_pointer input out];exact ports.outputWrite
  · rw [output_pointer input out];exact ports.lengthWrite
  · rw [output_pointer input out];exact ports.signWrite

end HermiteSVP.Lll.Digit32Floor
