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
private theorem finite_swap_threshold : 7 ^ 5524 * 2 ^ 1064 < (8 : Nat) ^ 5524 := by decide

theorem finite_swaps_lt {before after swaps : Nat}
    (initial : before ≤ 2 ^ 1064) (positive : 0 < after)
    (decay : 8 ^ swaps * after ≤ 7 ^ swaps * before) : swaps < 5524 := by
  by_contra tooMany
  have enough : 5524 ≤ swaps := by omega
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  rw [pow_add, pow_add] at decay
  have upper : (8 : Nat) ^ extra * (8 ^ 5524 * after) ≤
      8 ^ extra * (7 ^ 5524 * 2 ^ 1064) := calc
    _ = (8 ^ 5524 * 8 ^ extra) * after := by ring
    _ ≤ (7 ^ 5524 * 7 ^ extra) * before := decay
    _ = 7 ^ extra * (7 ^ 5524 * before) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) extra)
      (Nat.mul_le_mul_left _ initial)
  have lower := Nat.le_mul_of_pos_right ((8 : Nat) ^ 5524) positive
  have upper' := Nat.le_of_mul_le_mul_left upper (by positivity)
  exact (not_le_of_gt finite_swap_threshold) (lower.trans upper')

end HermiteSVP.RiscvCandidate
