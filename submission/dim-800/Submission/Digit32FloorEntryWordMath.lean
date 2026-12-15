import Submission.Digit32FloorEntryInput

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory Digit32MemorySplice
variable {whole : Image} {regions : Option MemoryRegions} {start heap n m : Nat} {s : State} {negative : Bool}

theorem Input.sourceA_mem (input : Input whole regions start s heap n m negative) (t : State)
    (frame : Frame s t (s.getReg .x17) (s.getReg .x20)) (i : Nat) (inside : i<n) :
    t.getMem (atOffset (s.getReg .x18) i)=s.getMem (atOffset (s.getReg .x18) i) := by
  apply frame _ (input.outA i inside).symm
  intro j hj
  change atOffset (s.getReg .x18) i≠control s (8*j)
  rw [input.control_address]
  exact (Digit32FloorGeometry.outside_control input.fits input.sourceA hj inside).symm

theorem Input.sourceD_mem (input : Input whole regions start s heap n m negative) (t : State)
    (frame : Frame s t (s.getReg .x17) (s.getReg .x20)) (i : Nat) (inside : i<m) :
    t.getMem (atOffset (s.getReg .x19) i)=s.getMem (atOffset (s.getReg .x19) i) := by
  apply frame _ (input.outD i inside).symm
  intro j hj
  change atOffset (s.getReg .x19) i≠control s (8*j)
  rw [input.control_address]
  exact (Digit32FloorGeometry.outside_control input.fits input.sourceD hj inside).symm

theorem canonical_leading (words : List Word) (canonical : Digit32Cell.Canonical words)
    (positive : 0<Digit32.value words) : Digit32.base^(words.length-1)≤Digit32.value words := by
  rcases canonical with zero|⟨nonempty,last⟩
  · rw [zero] at positive
    simp [Digit32.value] at positive
  · exact Digit32CompareMath.nonzero_last_lower words nonempty last

theorem canonical_top_zero (t : State) (pointer : Word) (count : Nat) (positive : 0<count)
    (digits : Digits (t.readWords pointer count)) (canonical : Digit32Cell.Canonical (t.readWords pointer count)) :
    t.getMem (atOffset pointer (count-1))=0 ↔ Digit32.value (t.readWords pointer count)=0 := by
  have top := NormalizedPrefixInputMemory.last_digit t pointer count positive digits
  constructor
  · intro zero
    by_contra no
    have vPositive : 0<Digit32.value (t.readWords pointer count) := by omega
    have leading := canonical_leading _ canonical vPositive
    rw [readWords_length] at leading
    have pos := Nat.div_pos leading (pow_pos (by decide : 0<Digit32.base) _)
    change (t.getMem (atOffset pointer (count-1))).toNat=_ at top
    rw [zero] at top
    change (0:Nat)=_ at top
    omega
  · intro zero
    rw [zero,Nat.zero_div] at top
    exact BitVec.eq_of_toNat_eq top

theorem Input.topD_spec (input : Input whole regions start s heap n m negative) :
    0<(topD s m).toNat ∧ (topD s m).toNat<Digit32.base := by
  have top := NormalizedPrefixInputMemory.last_digit s (s.getReg .x19) m input.mPositive input.dDigits
  have leading := canonical_leading _ input.dCanonical input.dPositive
  rw [readWords_length] at leading
  have positive := Nat.div_pos leading (pow_pos (by decide : 0<Digit32.base) _)
  have digit := NormalizedPrefixInputMemory.digit_mem s (s.getReg .x19) m (m-1)
    (by have p:=input.mPositive;omega) input.dDigits
  exact ⟨by change 0<(topD s m).toNat;rw [show (topD s m).toNat=_ from top];exact positive,digit⟩

private theorem and_small (word : Word) (negative : Bool) :
    Digit (LimbArithmetic.bitWord (word != 0) &&& LimbArithmetic.bitWord negative) := by
  cases negative <;> by_cases zero : word=0#64 <;>
    simp [Digit,LimbArithmetic.bitWord,bne_iff_ne,zero,Digit32.base]

private theorem small_magnitude (word : Word) (negative : Bool) (a d : Nat)
    (topZero : word=0 ↔ a=0) (small : a<d) :
    (LimbArithmetic.bitWord (word != 0) &&& LimbArithmetic.bitWord negative).toNat=
      Digit32FloorMath.magnitude negative a d := by
  rw [Digit32FloorMath.magnitude_small negative a d small]
  cases negative <;> by_cases zero : a=0
  all_goals have wz : (word=0) ↔ a=0 := topZero
  all_goals simp only [zero,true_and,false_and,Bool.true_eq,Bool.false_eq_true,ne_eq,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
  all_goals first
  | have wordZero : word=0 := topZero.mpr zero
    rw [wordZero];rfl
  | have wordNonzero : word≠0#64 := fun eq => zero (topZero.mp eq)
    simp [LimbArithmetic.bitWord,bne_iff_ne,wordNonzero]

theorem small_result {t : State} (input : Input whole regions start s heap n m negative)
    (basic : Basic s t n m negative) (small : magnitudeA s n<magnitudeD s m) :
    Digit ((smallState t).getReg .x2) ∧
    ((smallState t).getReg .x2).toNat=Digit32FloorMath.magnitude negative (magnitudeA s n) (magnitudeD s m) := by
  have effect : (smallState t).getReg .x2=
      LimbArithmetic.bitWord (s.getMem (atOffset (s.getReg .x18) (n-1)) != 0) &&& LimbArithmetic.bitWord negative := by
    rw [small_value,smallAddress,basic.numerator,last_address _ n input.nPositive,basic.keep .x18 (by simp [Kept]),
      input.sourceA_mem t basic.frame (n-1) (by have p:=input.nPositive;omega),basic.sign]
  rw [effect]
  exact ⟨and_small _ negative,small_magnitude _ negative _ _
    (canonical_top_zero s (s.getReg .x18) n input.nPositive input.aDigits input.aCanonical) small⟩

end HermiteSVP.Lll.Digit32FloorEntry
