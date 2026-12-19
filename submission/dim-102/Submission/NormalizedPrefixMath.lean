import Submission.NormalizedPrefix
import Submission.NormalizedCorrectionInvariant

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedPrefix
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32
open NormalizedEstimate

/-- Snapshot supplied by the outer quotient loop before the top-pair loads. -/
structure Input (s : State) (u v m : Nat) : Prop where
  mPositive : 0<m
  vPositive : 0<v
  dimension : (s.getReg .x22).toNat=m
  mask : (s.getReg .x25).toNat=base-1
  top : (s.getReg .x27).toNat=v/base^(m-1)
  topSmall : v/base^(m-1)<base
  normalized : base/2≤v/base^(m-1)
  window : u<v*base
  pair : (pairWord s).toNat=u/base^(m-1)
  nextV : 2≤m → (s.getReg .x28).toNat=(v/base^(m-2))%base
  nextU : 2≤m → (s.getMem (pairAddress s+signExtend12 (-16 : BitVec 12))).toNat=(u/base^(m-2))%base

theorem Input.topPositive {s : State} {u v m : Nat} (input : Input s u v m) :
    0<(s.getReg .x27).toNat := by
  rw [input.top]
  exact lt_of_lt_of_le (by decide : 0<base/2) input.normalized

theorem Input.capped_quotient {s : State} {u v m : Nat} (input : Input s u v m) :
    ((capState (prepareState s)).getReg .x10).toNat=estimate u v m := by
  rw [cap_nat,prepare_quotient,prepare_reserved s .x25 (by decide),input.mask,
    divu_value _ _ input.topPositive,input.pair,input.top]
  rfl

theorem Input.estimated_quotient {s : State} {u v m : Nat} (input : Input s u v m) :
    ((estimated s).getReg .x10).toNat=estimate u v m := by
  rw [estimated,remainder_reserved _ .x10 (by decide)]
  exact input.capped_quotient

theorem Input.estimated_remainder {s : State} {u v m : Nat} (input : Input s u v m) :
    ((estimated s).getReg .x26).toNat=
      u/base^(m-1)-estimate u v m*(v/base^(m-1)) := by
  let c := capState (prepareState s)
  have q := input.capped_quotient
  have qDigit : Digit (c.getReg .x10) := by
    change (c.getReg .x10).toNat<base
    rw [q]
    exact (estimate_range u v m input.vPositive input.normalized input.window).2.2
  have top : c.getReg .x27=s.getReg .x27 := by
    rw [cap_reserved _ .x27 (by decide),prepare_reserved s .x27 (by decide)]
  have topDigit : Digit (c.getReg .x27) := by
    change (c.getReg .x27).toNat<base
    rw [top,input.top]
    exact input.topSmall
  have pair : c.getReg .x4=pairWord s := by
    rw [cap_reserved _ .x4 (by decide),prepare_pair]
  have result := remainder_nat c qDigit topDigit (by
    rw [q,top,input.top,pair,input.pair]
    exact estimate_fits_pair u v m)
  rw [q,top,input.top,pair,input.pair] at result
  exact result

theorem branched_address (s : State) : (branched s).getReg .x31=pairAddress s := by
  rw [branched_getReg,estimated,remainder_reserved _ .x31 (by decide),
    cap_reserved _ .x31 (by decide),prepare_address]

theorem branched_lowerDigit (s : State) :
    NormalizedCorrection.lowerDigit (branched s)=s.getMem (pairAddress s+signExtend12 (-16 : BitVec 12)) := by
  unfold NormalizedCorrection.lowerDigit
  rw [branched_address]
  exact congrArg (fun mem => mem (pairAddress s+signExtend12 (-16 : BitVec 12))) (branched_memory s)

theorem Input.context {s : State} {u v m : Nat} (input : Input s u v m) (two : 2≤m) :
    NormalizedCorrection.Context (branched s) u v m (estimate u v m) := by
  refine ⟨two,?_,?_,(estimate_range u v m input.vPositive input.normalized input.window).2.2,
    ?_,input.topSmall,?_,?_,?_,estimate_fits_pair u v m⟩
  · rw [branched_getReg,estimated_reserved s .x25 (by decide)]
    exact input.mask
  · rw [branched_getReg]
    exact input.estimated_quotient
  · rw [branched_getReg,estimated_reserved s .x27 (by decide)]
    exact input.top
  · rw [branched_getReg,estimated_reserved s .x28 (by decide)]
    exact input.nextV two
  · rw [branched_lowerDigit]
    exact input.nextU two
  · rw [branched_getReg]
    exact input.estimated_remainder

theorem Input.dimension_iff {s : State} {u v m : Nat} (input : Input s u v m) : single s=true ↔ m=1 := by
  rw [HermiteSVP.Lll.NormalizedPrefix.single_iff]
  constructor
  · intro word
    have value := congrArg BitVec.toNat word
    rw [input.dimension] at value
    exact value
  · intro one
    apply BitVec.eq_of_toNat_eq
    rw [input.dimension,one]
    rfl

theorem Input.quotient_single {s : State} {u v m : Nat} (input : Input s u v m) (one : m=1) :
    ((state s).getReg .x10).toNat=u/v := by
  have control := input.dimension_iff.mpr one
  simp only [state,control,ite_true]
  rw [branched_getReg,input.estimated_quotient,one]
  exact estimate_single u v input.vPositive input.window

theorem Input.quotient_many {s : State} {u v m : Nat} (input : Input s u v m) (two : 2≤m) :
    ((state s).getReg .x10).toNat=
      KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2))
        (KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2)) (estimate u v m)) := by
  have notSingle : ¬single s=true := by rw [input.dimension_iff];omega
  have initial := input.context two
  have first := initial.after 64
  have second := first.after 32
  simp only [state,notSingle,Bool.false_eq_true,ite_false]
  split
  · exact second.quotient
  · rename_i done
    have test := NormalizedCorrection.test_nat (branched s) initial.mask initial.digitQ initial.digitV initial.digitU
    rw [initial.quotient,initial.nextV,initial.nextU,initial.rhat] at test
    have compare := prefix_correction_test u v m (estimate u v m) two initial.small initial.fits
    rw [Nat.mul_comm (u/base^(m-1)-estimate u v m*(v/base^(m-1))) base] at test
    have noCorrection : ¬u/base^(m-2)<estimate u v m*(v/base^(m-2)) := by
      intro yes
      exact done (test.mpr (compare.mpr yes))
    have fixed : KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2)) (estimate u v m)=estimate u v m := by
      simp [KnuthDivision.correct,noCorrection]
    rw [fixed,fixed]
    exact first.quotient.trans fixed

theorem Input.quotient_range {s : State} {u v m : Nat} (input : Input s u v m) :
    u/v≤((state s).getReg .x10).toNat ∧ ((state s).getReg .x10).toNat≤u/v+1 ∧
      ((state s).getReg .x10).toNat<base := by
  by_cases one : m=1
  · rw [input.quotient_single one]
    refine ⟨le_rfl,by omega,?_⟩
    exact (Nat.div_lt_iff_lt_mul input.vPositive).mpr (by simpa only [Nat.mul_comm] using input.window)
  · have two : 2≤m := by have positive := input.mPositive;omega
    rw [input.quotient_many two]
    have range := corrected_range u v m input.vPositive two input.normalized input.window
    refine ⟨range.1,range.2,?_⟩
    exact (NormalizedCorrection.correct_le _ _ _).trans_lt
      ((NormalizedCorrection.correct_le _ _ _).trans_lt
        (estimate_range u v m input.vPositive input.normalized input.window).2.2)

end HermiteSVP.Lll.NormalizedPrefix

#print axioms HermiteSVP.Lll.NormalizedPrefix.Input.context
#print axioms HermiteSVP.Lll.NormalizedPrefix.Input.quotient_single
#print axioms HermiteSVP.Lll.NormalizedPrefix.Input.quotient_many
#print axioms HermiteSVP.Lll.NormalizedPrefix.Input.quotient_range
