import Submission.Digit32FloorEntryInput
import Submission.Digit32FloorBodyComplete
import Submission.Digit32FloorDirect

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory Digit32MemorySplice

variable {whole : Image} {regions : Option MemoryRegions} {start : Nat} {s t : State}
  {heap n m : Nat} {negative : Bool}

theorem Input.u_address (input : Input whole regions start s heap n m negative) :
    uPointer s=Digit32FloorGeometry.u heap := input.control_address 128

theorem Input.v_address (input : Input whole regions start s heap n m negative) :
    vPointer s=Digit32FloorGeometry.v heap := input.control_address 144179336

theorem Input.q_address (input : Input whole regions start s heap n m negative) :
    qPointer s=Digit32FloorGeometry.q heap := input.control_address 288358536

theorem Input.aFits (input : Input whole regions start s heap n m negative) : magnitudeA s n<Digit32.base^n := by
  simpa only [magnitudeA,readWords_length] using value_bound _ input.aDigits

theorem Input.dFits (input : Input whole regions start s heap n m negative) : magnitudeD s m<Digit32.base^m := by
  simpa only [magnitudeD,readWords_length] using value_bound _ input.dDigits

theorem Input.dLeading (input : Input whole regions start s heap n m negative) : Digit32.base^(m-1)≤magnitudeD s m := by
  rcases input.dCanonical with zero|⟨nonempty,last⟩
  · have no := input.dPositive
    unfold magnitudeD at no
    rw [zero] at no
    change 0<0 at no
    omega
  · simpa only [magnitudeD,readWords_length] using Digit32CompareMath.nonzero_last_lower _ nonempty last

theorem Greater.divisor_source (input : Input whole regions start s heap n m negative)
    (exit : Greater start s t n m negative) : Digit32Floor.Middle.divisorSource t=s.getReg .x19 := by
  have saved := exit.spills 1 (by decide)
  change t.getMem (s.getReg .x17+8)=s.getReg .x19 at saved
  rw [Digit32Floor.Middle.divisorSource,exit.registers .x17 (by simp)]
  exact saved

theorem Greater.shift_value (input : Input whole regions start s heap n m negative)
    (exit : Greater start s t n m negative) :
    (t.getReg .x10).toNat=normalizationShift (magnitudeD s m/Digit32.base^(m-1)) := by
  have top := Digit32Floor.Middle.top_value s (s.getReg .x19) m input.mPositive input.dDigits
  have topPositive : 0<magnitudeD s m/Digit32.base^(m-1) :=
    Nat.div_pos input.dLeading (pow_pos (by decide) _)
  have topSmall : magnitudeD s m/Digit32.base^(m-1)<Digit32.base := by
    have high := (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0<Digit32.base) (m-1))).mpr
      (show magnitudeD s m<Digit32.base*Digit32.base^(m-1) by
        rw [← pow_succ'];simpa only [Nat.sub_add_cancel (show 1≤m by have h:=input.mPositive;omega)] using input.dFits)
    exact high
  have bound := (normalizationShift_spec _ topPositive topSmall).1
  change (topD s m).toNat=magnitudeD s m/Digit32.base^(m-1) at top
  rw [exit.shift,BitVec.toNat_ofNat,top,Nat.mod_eq_of_lt (by omega)]

theorem Greater.value_input (input : Input whole regions start s heap n m negative)
    (exit : Greater start s t n m negative) :
    Digit32Floor.Middle.ValueInput t heap n m (magnitudeA s n) (magnitudeD s m) := by
  have normalized := normalization_bounds (magnitudeD s m) m input.mPositive input.dLeading input.dFits
  refine ⟨⟨exit.count,exit.numerator,exit.denominator,exit.destination.trans exit.u.symm⟩,
    ⟨(exit.registers .x17 (by simp)).trans input.base,exit.destination.trans input.u_address,
      exit.v.trans input.v_address,exit.q.trans input.q_address⟩,
    input.fits,input.mPositive,exit.ordered,input.nCapacity,?_,?_,?_,?_,?_,?_,input.aFits,input.dLeading,
    exit.small,exit.zero,?_,?_⟩
  · rw [exit.source];exact input.sourceA
  · rw [exit.divisor_source input];exact input.sourceD
  · rw [exit.source,exit.sourceA];exact input.aDigits
  · rw [exit.divisor_source input,exit.sourceD];exact input.dDigits
  · rw [exit.source,exit.sourceA];rfl
  · rw [exit.divisor_source input,exit.sourceD];rfl
  · rw [exit.shift_value input];exact normalized.1
  · rw [exit.shift_value input];exact normalized.2.1

theorem Greater.output_input (input : Input whole regions start s heap n m negative)
    (exit : Greater start s t n m negative) :
    Digit32Floor.OutputInput t heap n m (s.getReg .x20) negative := by
  refine ⟨?_,?_,?_,?_,?_,input.outRoom,input.outSpace,input.output⟩
  · rw [Digit32FloorGeometry.control,← input.control_address (8*2)];exact exit.spills 2 (by decide)
  · rw [Digit32FloorGeometry.control,← input.control_address (8*4)]
    exact (exit.spills 4 (by decide)).trans input.mWord
  · rw [Digit32FloorGeometry.control,← input.control_address (8*5)]
    exact (exit.spills 5 (by decide)).trans input.sign
  · rw [Digit32FloorGeometry.control,← input.control_address (8*8)];exact exit.uSpill.trans input.u_address
  · rw [Digit32FloorGeometry.control,← input.control_address (8*10)];exact exit.qSpill.trans input.q_address

theorem Greater.ports (input : Input whole regions start s heap n m negative)
    (exit : Greater start s t n m negative) :
    Digit32Floor.Ports whole regions t heap n m (s.getReg .x20) := by
  refine ⟨input.workspace,?_,?_,input.outRead,input.outWrite,input.outLength,input.outSign⟩
  · rw [exit.source];exact input.nRead
  · rw [exit.divisor_source input];exact input.mRead

theorem Direct.input (input : Input whole regions start s heap n m negative)
    (exit : Direct start s t n m negative) :
    Digit32Floor.DirectInput t (s.getReg .x20) n negative
      ((Digit32FloorMath.signedNat negative (magnitudeA s n)).fdiv (magnitudeD s m : Int)) := by
  refine ⟨input.nPositive,exit.count,exit.destination,exit.output,exit.sign,exit.digit,?_,input.outRoom,?_⟩
  · rw [exit.magnitude];exact Digit32FloorMath.floor_exact negative _ _ input.dPositive
  · have pos:=input.nPositive;have space:=input.outSpace;omega

theorem Input.aLength (input : Input whole regions start s heap n m negative) :
    Digit32Cell.usedLength s (s.getReg .x18)=n := by
  change (inputN s).toNat=n
  rw [input.nWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h:=input.nCapacity;omega)]

theorem Input.dLength (input : Input whole regions start s heap n m negative) :
    Digit32Cell.usedLength s (s.getReg .x19)=m := by
  change (inputM s).toNat=m
  rw [input.mWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h:=input.mCapacity;omega)]

theorem Input.aSign (input : Input whole regions start s heap n m negative) :
    Digit32Cell.sign s (s.getReg .x18)=negative := by
  have same := input.sign
  change LimbArithmetic.bitWord (Digit32Cell.sign s (s.getReg .x18))=LimbArithmetic.bitWord negative at same
  cases h : Digit32Cell.sign s (s.getReg .x18) <;> cases negative <;> simp_all [LimbArithmetic.bitWord]

theorem Input.aValue (input : Input whole regions start s heap n m negative) :
    Digit32Cell.value s (s.getReg .x18)=Digit32FloorMath.signedNat negative (magnitudeA s n) := by
  rw [Digit32Cell.value,input.aSign,Digit32Cell.words,input.aLength]
  rfl

theorem Input.dValue (input : Input whole regions start s heap n m negative)
    (positive : 0<Digit32Cell.value s (s.getReg .x19)) :
    Digit32Cell.value s (s.getReg .x19)=(magnitudeD s m : Int) := by
  unfold Digit32Cell.value Digit32Cell.words at *
  rw [input.dLength] at *
  cases sign : Digit32Cell.sign s (s.getReg .x19)
  · rfl
  · simp only [sign,Digit32Cell.signedValue,Bool.true_eq,ite_true] at positive
    have nonnegative : (0 : Int)≤Digit32.value (s.readWords (s.getReg .x19) m) := Int.natCast_nonneg _
    omega

theorem Common.outside_frame (input : Input whole regions start s heap n m negative)
    (common : Common s t n m negative) (address : Word)
    (scratchOutside : address.toNat<heap ∨ heap+Digit32FloorGeometry.bytes≤address.toNat)
    (outputApart : address≠s.getReg .x20) : t.getMem address=s.getMem address := by
  have single : Digit32FloorGeometry.OutsideScratch heap address 1 := by
    intro i hi
    have zero : i=0 := by omega
    subst i
    simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using scratchOutside
  apply common.frame address outputApart
  intro i hi
  change address≠control s (8*i)
  rw [input.control_address]
  simpa only [Digit32FloorGeometry.control,atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using
    (Digit32FloorGeometry.outside_control input.fits single hi (show 0<1 by decide)).symm

end HermiteSVP.Lll.Digit32FloorEntry
