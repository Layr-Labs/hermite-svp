import Submission.Digit32FloorEntryWordMath

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory Digit32MemorySplice
variable {whole : Image} {regions : Option MemoryRegions} {start heap n m : Nat} {s t : State} {negative : Bool}

theorem direct_finish (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) (basic : Basic s t n m negative)
    (pc : t.pc=pcAt start 33) (digit : Digit (t.getReg .x2))
    (magnitude : (t.getReg .x2).toNat=Digit32FloorMath.magnitude negative (magnitudeA s n) (magnitudeD s m)) :
    Direct start s (directJump t) n m negative ∧ Cps whole regions t (directJump t) 4 := by
  have output : t.getReg .x20=s.getReg .x20 := basic.keep .x20 (by simp [Kept])
  have common := basic.common input
  have frame : Frame s (directJump t) (s.getReg .x17) (s.getReg .x20) := by
    apply basic.frame.trans
    rw [← output]
    exact direct_allFrame t (s.getReg .x17)
  constructor
  · refine ⟨⟨?_,?_,frame,input.sourceA_frame _ frame,input.sourceD_frame _ frame,?_⟩,
      directJump_pc t start pc,(directJump_values t).1,(directJump_values t).2.1.trans output,
      (directJump_values t).2.2.trans output,?_,?_⟩
    · intro r hr
      have apart : r∉[.x19,.x31] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl <;> simp
      exact (directJump_register t r apart).trans (common.registers r hr)
    · exact (directJump_register t .x28 (by simp)).trans basic.sign
    · intro i hi
      have written := direct_frame t (control s (8*i)) (by
        rw [output]
        exact (input.output_control i (by omega)).symm)
      exact written.trans (basic.spills i hi)
    · rw [← output,direct_written];exact digit
    · rw [← output,direct_written];exact magnitude
  · apply directJump_cps whole start bounded placed regions t pc
    apply direct_safe
    rw [output]
    have write := input.outWrite 0 input.nPositive
    simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using write

theorem small_exit (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) (basic : Basic s t n m negative)
    (pc : t.pc=pcAt start 28) (small : magnitudeA s n<magnitudeD s m) :
    Direct start s (directJump (smallState t)) n m negative ∧ Cps whole regions t (directJump (smallState t)) 9 := by
  have next : Basic s (smallState t) n m negative := basic.transfer (small_memory t)
    (fun r hr => small_register t r (by simp_all))
  have result := small_result input basic small
  have completed := direct_finish input bounded placed next (small_pc t start pc) result.1 result.2
  refine ⟨completed.1,?_⟩
  have prepared : Cps whole regions t (smallState t) 5 := by
    apply small_cps whole start bounded placed regions t pc
    apply small_safe
    rw [basic.numerator,last_address _ n input.nPositive,basic.keep .x18 (by simp [Kept])]
    exact input.nRead (n-1) (by have positive:=input.nPositive;omega)
  exact prepared.trans completed.2

theorem equal_exit (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) (basic : Basic s t n m negative)
    (pc : t.pc=pcAt start 26) (equal : magnitudeA s n=magnitudeD s m) :
    Direct start s (directJump (equalJump t)) n m negative ∧ Cps whole regions t (directJump (equalJump t)) 6 := by
  have next : Basic s (equalJump t) n m negative := basic.transfer (equalJump_memory t)
    (fun r hr => equalJump_register t r (by simp_all))
  have digit : Digit ((equalJump t).getReg .x2) := by
    rw [equalJump_one]
    change (1 : Nat)<Digit32.base
    decide
  have magnitude : ((equalJump t).getReg .x2).toNat=
      Digit32FloorMath.magnitude negative (magnitudeA s n) (magnitudeD s m) := by
    rw [equalJump_one,equal,Digit32FloorMath.magnitude_equal negative _ input.dPositive]
    rfl
  have completed := direct_finish input bounded placed next (equalJump_pc t start pc) digit magnitude
  exact ⟨completed.1,(equalJump_cps whole start bounded placed regions t pc).trans completed.2⟩

end HermiteSVP.Lll.Digit32FloorEntry
