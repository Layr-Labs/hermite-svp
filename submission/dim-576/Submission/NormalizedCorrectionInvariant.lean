import Submission.NormalizedCorrectionMath

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedCorrection
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32

/-- Meaning of the fixed numerator/divisor prefix registers between corrections. -/
structure Context (s : State) (u v m q : Nat) : Prop where
  two : 2≤m
  mask : (s.getReg .x25).toNat=base-1
  quotient : (s.getReg .x10).toNat=q
  small : q<base
  top : (s.getReg .x27).toNat=v/base^(m-1)
  topSmall : v/base^(m-1)<base
  nextV : (s.getReg .x28).toNat=(v/base^(m-2))%base
  nextU : (lowerDigit s).toNat=(u/base^(m-2))%base
  rhat : (s.getReg .x26).toNat=u/base^(m-1)-q*(v/base^(m-1))
  fits : q*(v/base^(m-1))≤u/base^(m-1)

theorem Context.digitQ {s : State} {u v m q : Nat} (ctx : Context s u v m q) :
    Digit (s.getReg .x10) := by change (s.getReg .x10).toNat<base;rw [ctx.quotient];exact ctx.small
theorem Context.digitV {s : State} {u v m q : Nat} (ctx : Context s u v m q) :
    Digit (s.getReg .x28) := by
  change (s.getReg .x28).toNat<base
  rw [ctx.nextV]
  exact Nat.mod_lt _ (by decide)
theorem Context.digitU {s : State} {u v m q : Nat} (ctx : Context s u v m q) :
    Digit (lowerDigit s) := by
  change (lowerDigit s).toNat<base
  rw [ctx.nextU]
  exact Nat.mod_lt _ (by decide)
theorem Context.digitTop {s : State} {u v m q : Nat} (ctx : Context s u v m q) :
    Digit (s.getReg .x27) := by
  change (s.getReg .x27).toNat<base
  rw [ctx.top]
  exact ctx.topSmall

theorem lowerDigit_preserved (s : State) (off : BitVec 13) :
    lowerDigit (state s off)=lowerDigit s := by
  unfold lowerDigit
  rw [state_reserved s off .x31 (by decide)]
  exact congrArg (fun mem => mem (s.getReg .x31+signExtend12 (-16 : BitVec 12))) (state_memory s off)

theorem correct_le (highU highV q : Nat) : KnuthDivision.correct highU highV q≤q := by
  unfold KnuthDivision.correct
  split <;> omega

theorem Context.after {s : State} {u v m q : Nat} (ctx : Context s u v m q) (off : BitVec 13) :
    Context (state s off) u v m (KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2)) q) := by
  let q' := KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2)) q
  have value : ((state s off).getReg .x10).toNat=q' :=
    implements_prefix_correction s off u v m q ctx.two ctx.mask ctx.quotient ctx.digitQ
      ctx.nextV ctx.nextU ctx.rhat ctx.fits
  have decrease : q'≤q := correct_le _ _ _
  have qState := state_q_nat s off ctx.mask ctx.digitQ ctx.digitV ctx.digitU
  rw [value,ctx.quotient] at qState
  have rState := state_rhat_nat s off ctx.mask ctx.digitQ ctx.digitV ctx.digitTop ctx.digitU
  rw [ctx.rhat,ctx.top] at rState
  refine ⟨ctx.two,?_,value,decrease.trans_lt ctx.small,?_,ctx.topSmall,?_,?_,?_,
    (Nat.mul_le_mul_right _ decrease).trans ctx.fits⟩
  · rw [state_reserved s off .x25 (by decide)]
    exact ctx.mask
  · rw [state_reserved s off .x27 (by decide)]
    exact ctx.top
  · rw [state_reserved s off .x28 (by decide)]
    exact ctx.nextV
  · rw [lowerDigit_preserved]
    exact ctx.nextU
  · change ((state s off).getReg .x26).toNat=u/base^(m-1)-q'*(v/base^(m-1))
    by_cases correct : needsCorrection s=true
    · have positive := correction_positive s ctx.mask ctx.digitQ ctx.digitV ctx.digitU correct
      rw [ctx.quotient] at positive
      simp only [correct,ite_true] at qState rState
      rw [qState,rState]
      exact (correction_remainder _ _ q positive ctx.fits).symm
    · simp only [correct,Bool.false_eq_true,ite_false] at qState rState
      rw [qState,rState]

end HermiteSVP.Lll.NormalizedCorrection

#print axioms HermiteSVP.Lll.NormalizedCorrection.Context.after
#print axioms HermiteSVP.Lll.NormalizedCorrection.lowerDigit_preserved
