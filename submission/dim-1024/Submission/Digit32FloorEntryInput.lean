import Submission.Digit32FloorEntryTypes

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory SignedMemory Digit32MemorySplice
variable {whole : Image} {regions : Option MemoryRegions} {start heap n m : Nat} {s : State} {negative : Bool}

theorem Input.control_address (input : Input whole regions start s heap n m negative) (off : Nat) :
    control s off=Digit32FloorGeometry.address heap off := by
  rw [control,input.base,← BitVec.ofNat_add]
  rfl

theorem Input.control_space (input : Input whole regions start s heap n m negative) :
    (s.getReg .x17).toNat+128≤2^64 := by
  have room := input.fits.space
  unfold Digit32FloorGeometry.bytes at room
  rw [input.base,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : heap<2^64)]
  omega

theorem Input.control_write (input : Input whole regions start s heap n m negative) (i : Nat) (inside : i<16) :
    Write whole regions (control s (8*i)) := by
  rw [input.control_address]
  have port := Digit32FloorGeometry.control_access input.workspace inside
  exact ⟨port.2.1,port.2.2⟩

theorem Input.output_control (input : Input whole regions start s heap n m negative) (i : Nat) (inside : i<16) :
    s.getReg .x20≠control s (8*i) := by
  rw [input.control_address]
  have apart := (Digit32FloorGeometry.outside_control input.fits input.output inside input.nPositive).symm
  simpa only [Digit32FloorGeometry.control,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using apart

theorem Input.sourceA_frame (input : Input whole regions start s heap n m negative) (t : State)
    (frame : Frame s t (s.getReg .x17) (s.getReg .x20)) :
    t.readWords (s.getReg .x18) n=s.readWords (s.getReg .x18) n := by
  apply readWords_of_frame
  intro i hi
  apply frame _ (input.outA i hi).symm
  intro j hj
  change atOffset (s.getReg .x18) i≠control s (8*j)
  rw [input.control_address]
  exact (Digit32FloorGeometry.outside_control input.fits input.sourceA hj hi).symm

theorem Input.sourceD_frame (input : Input whole regions start s heap n m negative) (t : State)
    (frame : Frame s t (s.getReg .x17) (s.getReg .x20)) :
    t.readWords (s.getReg .x19) m=s.readWords (s.getReg .x19) m := by
  apply readWords_of_frame
  intro i hi
  apply frame _ (input.outD i hi).symm
  intro j hj
  change atOffset (s.getReg .x19) i≠control s (8*j)
  rw [input.control_address]
  exact (Digit32FloorGeometry.outside_control input.fits input.sourceD hj hi).symm

theorem Basic.transfer {t u : State} (basic : Basic s t n m negative) (memory : u.mem=t.mem)
    (registers : ∀r,r∉[.x2,.x3,.x4,.x5,.x6,.x7] → u.getReg r=t.getReg r) : Basic s u n m negative := by
  refine ⟨?_,?_,?_,?_,basic.frame.trans (Frame.of_mem memory _ _),?_⟩
  · intro r apart
    exact (registers r (by simp_all [Kept])).trans (basic.keep r apart)
  · exact (registers .x22 (by simp)).trans basic.numerator
  · exact (registers .x23 (by simp)).trans basic.denominator
  · exact (registers .x28 (by simp)).trans basic.sign
  · intro i hi
    exact (congrArg (fun mem => mem (control s (8*i))) memory).trans (basic.spills i hi)

theorem Basic.common {t : State} (input : Input whole regions start s heap n m negative)
    (basic : Basic s t n m negative) : Common s t n m negative := by
  refine ⟨?_,basic.sign,basic.frame,input.sourceA_frame t basic.frame,input.sourceD_frame t basic.frame,basic.spills⟩
  intro r member
  apply basic.keep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> simp [Kept]

theorem Basic.wordsA {t : State} (input : Input whole regions start s heap n m negative)
    (basic : Basic s t n m negative) :
    t.readWords (t.getReg .x18) n=s.readWords (s.getReg .x18) n := by
  rw [basic.keep .x18 (by simp [Kept])]
  exact input.sourceA_frame t basic.frame

theorem Basic.wordsD {t : State} (input : Input whole regions start s heap n m negative)
    (basic : Basic s t n m negative) :
    t.readWords (t.getReg .x19) m=s.readWords (s.getReg .x19) m := by
  rw [basic.keep .x19 (by simp [Kept])]
  exact input.sourceD_frame t basic.frame

theorem Basic.lengths {t : State} (input : Input whole regions start s heap n m negative)
    (basic : Basic s t n m negative) : (t.getReg .x22).toNat=n ∧ (t.getReg .x23).toNat=m := by
  rw [basic.numerator,basic.denominator,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have h := input.nCapacity;omega : n<2^64),
    Nat.mod_eq_of_lt (by have h := input.mCapacity;omega : m<2^64)]
  exact ⟨rfl,rfl⟩

theorem header_basic (input : Input whole regions start s heap n m negative) :
    Basic s (headerState s) n m negative := by
  refine ⟨?_,(header_values s).1.trans input.nWord,(header_values s).2.1.trans input.mWord,
    (header_values s).2.2.trans input.sign,header_allFrame s (s.getReg .x20),header_spills s input.control_space⟩
  intro r apart
  exact header_register s r (by simp_all [Kept])

theorem header_run (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) : Cps whole regions s (headerState s) 10 := by
  apply header_cps whole start bounded placed regions s input.pc
  apply header_safe whole regions s input.nHeader input.mHeader input.signHeader
  intro off member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact input.control_write 0 (by decide)
  · exact input.control_write 1 (by decide)
  · exact input.control_write 2 (by decide)
  · exact input.control_write 3 (by decide)
  · exact input.control_write 4 (by decide)
  · exact input.control_write 5 (by decide)

theorem Input.a_smaller (input : Input whole regions start s heap n m negative) (shorter : n<m) :
    magnitudeA s n<magnitudeD s m := by
  apply Digit32CompareMath.longer_gt _ _
    (List.ne_nil_of_length_pos (by rw [readWords_length];exact input.nPositive)) input.aDigits input.dCanonical
  simpa only [readWords_length] using shorter

theorem Input.d_smaller (input : Input whole regions start s heap n m negative) (shorter : m<n) :
    magnitudeD s m<magnitudeA s n := by
  apply Digit32CompareMath.longer_gt _ _
    (List.ne_nil_of_length_pos (by rw [readWords_length];exact input.mPositive)) input.dDigits input.aCanonical
  simpa only [readWords_length] using shorter

theorem Input.ordered (input : Input whole regions start s heap n m negative)
    (greater : magnitudeD s m<magnitudeA s n) : m≤n := by
  by_contra no
  have opposite := input.a_smaller (by omega)
  omega

theorem last_address (address : Word) (count : Nat) (positive : 0<count) :
    (address+(BitVec.ofNat 64 count <<< 3))-8=atOffset address (count-1) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change (address+BitVec.ofNat 64 count*BitVec.ofNat 64 8)-8=_
  rw [← BitVec.ofNat_mul]
  have index : count*8=8*(count-1)+8 := by omega
  rw [index,BitVec.ofNat_add,← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

end HermiteSVP.Lll.Digit32FloorEntry
