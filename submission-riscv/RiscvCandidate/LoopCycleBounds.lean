import RiscvCandidate.LLLLoopBound

/-! Combining progress traces and bounding the number of swaps on the finite input domain. -/
namespace HermiteSVP.RiscvCandidate

theorem ProgressTrace.append {n before first middle midpoint after last
    firstSteps firstSwaps lastSteps lastSwaps : Nat}
    (prefixTrace : ProgressTrace n before first middle midpoint firstSteps firstSwaps)
    (suffixTrace : ProgressTrace n middle midpoint after last lastSteps lastSwaps) :
    ProgressTrace n before first after last (firstSteps + lastSteps) (firstSwaps + lastSwaps) := by
  induction prefixTrace with
  | refl => simpa using suffixTrace
  | advance running rest ih =>
    simpa only [Nat.succ_add] using ProgressTrace.advance running (ih suffixTrace)
  | swap running decay rest ih =>
    simpa only [Nat.succ_add] using ProgressTrace.swap running decay (ih suffixTrace)

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 6000 in
private theorem finite_swap_threshold : 77 ^ 3345 * 2 ^ 1064 < (96 : Nat) ^ 3345 := by decide

theorem finite_swaps_lt {before after swaps : Nat}
    (initial : before ≤ 2 ^ 1064) (positive : 0 < after)
    (decay : 96 ^ swaps * after ≤ 77 ^ swaps * before) : swaps < 3345 := by
  by_contra tooMany
  have enough : 3345 ≤ swaps := by omega
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [pow_add, pow_add] at decay
  have upper : (96 : Nat) ^ extra * (96 ^ 3345 * after) ≤
      96 ^ extra * (77 ^ 3345 * 2 ^ 1064) := calc
    _ = (96 ^ 3345 * 96 ^ extra) * after := by ring
    _ ≤ (77 ^ 3345 * 77 ^ extra) * before := decay
    _ = 77 ^ extra * (77 ^ 3345 * before) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) extra)
      (Nat.mul_le_mul_left _ initial)
  have lower := Nat.le_mul_of_pos_right ((96 : Nat) ^ 3345) positive
  have upper' := Nat.le_of_mul_le_mul_left upper (by positivity)
  exact (not_le_of_gt finite_swap_threshold) (lower.trans upper')

end HermiteSVP.RiscvCandidate
