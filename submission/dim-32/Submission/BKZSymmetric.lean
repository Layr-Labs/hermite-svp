import Mathlib.Data.Real.Basic
import Mathlib.Tactic
/-! Order-independent enumeration envelopes. Balancing two adjacent GSO
lengths under a failing Lovasz swap cannot increase any elementary symmetric
polynomial of reciprocal GSO lengths (including an outward affine padding).
This permits the final LLL pass without discarding the descending BKZ
rank-envelope. -/
namespace HermiteSVP.BKZ
set_option autoImplicit false
set_option maxHeartbeats 0

def eSym : List ℝ → Nat → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::xs, m+1 => eSym xs (m+1) + a * eSym xs m

theorem eSym_zero (xs : List ℝ) : eSym xs 0 = 1 := by cases xs <;> rfl

theorem eSym_nonneg (xs : List ℝ) (hx : ∀ a ∈ xs, 0 ≤ a) (m : Nat) :
    0 ≤ eSym xs m := by
  induction xs generalizing m with
  | nil => cases m <;> simp [eSym]
  | cons a xs ih =>
    cases m with
    | zero => simp [eSym]
    | succ m =>
      have htail : ∀ b ∈ xs, 0 ≤ b := fun b hb => hx b (by simp [hb])
      exact add_nonneg (ih htail _) (mul_nonneg (hx a (by simp)) (ih htail _))

theorem eSym_cons_mono {a b : ℝ} {xs ys : List ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hx : ∀ z ∈ ys, 0 ≤ z)
    (h : ∀ m, eSym xs m ≤ eSym ys m) (m : Nat) :
    eSym (a::xs) m ≤ eSym (b::ys) m := by
  cases m with
  | zero => simp [eSym]
  | succ m =>
    simp only [eSym]
    exact add_le_add (h _) ((mul_le_mul_of_nonneg_left (h _) ha).trans (mul_le_mul_of_nonneg_right hab (eSym_nonneg ys hx _)))

theorem eSym_pair_mono {a b c d : ℝ} {tail : List ℝ}
    (h : ∀ z ∈ tail, 0 ≤ z) (hs : c+d ≤ a+b) (hp : c*d ≤ a*b) (m : Nat) :
    eSym (c::d::tail) m ≤ eSym (a::b::tail) m := by
  cases m with
  | zero => simp [eSym]
  | succ m =>
    cases m with
    | zero =>
      simp only [eSym, eSym_zero, mul_one]
      linarith
    | succ m =>
      simp only [eSym]
      calc _ = eSym tail (m+2) + (c+d) * eSym tail (m+1) + (c*d) * eSym tail m := by ring
        _ ≤ eSym tail (m+2) + (a+b) * eSym tail (m+1) + (a*b) * eSym tail m := by
          exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hs (eSym_nonneg tail h _)) _)
            (mul_le_mul_of_nonneg_right hp (eSym_nonneg tail h _))
        _ = _ := by ring

/-- Product preservation and moving both positive axes between the old
extremes implies their sum decreases. This is the two-coordinate
multiplicative majorization property. -/
theorem balanced_sum {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hab : a ≤ b)
    (hlo : a ≤ c) (hhi : c ≤ b) (hp : c*d = a*b) :
    c+d ≤ a+b := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  have he : c * (c+d) ≤ c * (a+b) := by nlinarith
  exact le_of_mul_le_mul_left he hc

/-- Clamping below one, then applying any nonnegative affine padding, still
preserves the pair-sum and pair-product inequalities. Clamping is useful
because the enumerator's round-up errors need a positive axis lower bound. -/
theorem balanced_padded_clamp {a b c d f g : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hlo : a ≤ c) (hhi : c ≤ b) (hp : c*d = a*b)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f * max 1 c + g) + (f * max 1 d + g) ≤
      (f * max 1 a + g) + (f * max 1 b + g) ∧
    (f * max 1 c + g) * (f * max 1 d + g) ≤
      (f * max 1 a + g) * (f * max 1 b + g) := by
  have hdlo : a ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hhi ha.le
    have hh' : c*a ≤ c*d := by linarith only [hh, hp]
    exact le_of_mul_le_mul_left hh' hc
  have hdhi : d ≤ b := by
    have hh := mul_le_mul_of_nonneg_right hlo hb.le
    have hh' : c*d ≤ c*b := by linarith only [hh, hp]
    exact le_of_mul_le_mul_left hh' hc
  have hsum := balanced_sum ha hb hc hd hab hlo hhi hp
  have hs : max 1 c + max 1 d ≤ max 1 a + max 1 b := by
    rcases le_total b 1 with h | h
    · simp [max_eq_left h, max_eq_left (hab.trans h), max_eq_left (hhi.trans h), max_eq_left (hdhi.trans h)]
    rcases le_total 1 a with h' | h'
    · simpa [max_eq_right h', max_eq_right (h'.trans hab), max_eq_right (h'.trans hlo), max_eq_right (h'.trans hdlo)] using hsum
    rw [max_eq_left h', max_eq_right h]
    rcases le_total c 1 with hc1 | hc1 <;> rcases le_total d 1 with hd1 | hd1
    · rw [max_eq_left hc1, max_eq_left hd1]; linarith
    · rw [max_eq_left hc1, max_eq_right hd1]; linarith
    · rw [max_eq_right hc1, max_eq_left hd1]; linarith
    · rw [max_eq_right hc1, max_eq_right hd1]; linarith
  have hprod : max 1 c * max 1 d ≤ max 1 a * max 1 b := by
    rcases le_total b 1 with h | h
    · simp [max_eq_left h, max_eq_left (hab.trans h), max_eq_left (hhi.trans h), max_eq_left (hdhi.trans h)]
    rcases le_total 1 a with h' | h'
    · simpa [max_eq_right h', max_eq_right (h'.trans hab), max_eq_right (h'.trans hlo), max_eq_right (h'.trans hdlo)] using hp.le
    rw [max_eq_left h', max_eq_right h, one_mul]
    rcases le_total c 1 with hc1 | hc1 <;> rcases le_total d 1 with hd1 | hd1
    · rw [max_eq_left hc1, max_eq_left hd1, one_mul]; exact h
    · simpa [max_eq_left hc1, max_eq_right hd1] using hdhi
    · simpa [max_eq_right hc1, max_eq_left hd1] using hhi
    · rw [max_eq_right hc1, max_eq_right hd1, hp]
      exact (mul_le_mul_of_nonneg_right h' hb.le).trans_eq (one_mul b)
  constructor
  · have := mul_le_mul_of_nonneg_left hs hf
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hs (mul_nonneg hf hg)
    have h2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg f)
    nlinarith only [h1,h2]

/-- Every coefficient, in any surrounding prefix and suffix, is
nonincreasing through one balanced adjacent swap. -/
theorem eSym_swap_in_context (pre tail : List ℝ) {a b c d : ℝ}
    (hpre : ∀ z ∈ pre, 0 ≤ z) (htail : ∀ z ∈ tail, 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : c+d ≤ a+b) (hp : c*d ≤ a*b) (m : Nat) :
    eSym (pre ++ c::d::tail) m ≤ eSym (pre ++ a::b::tail) m := by
  induction pre generalizing m with
  | nil => exact eSym_pair_mono htail hs hp m
  | cons z zs ih =>
    simp only [List.cons_append]
    apply eSym_cons_mono (hpre z (by simp)) le_rfl
    · intro w hw
      simp only [List.mem_append, List.mem_cons] at hw
      rcases hw with hz|rfl|rfl|hw
      · exact hpre w (by simp [hz])
      · exact ha
      · exact hb
      · exact htail w hw
    · intro m
      exact ih (fun w hw => hpre w (by simp [hw])) m

#print axioms balanced_padded_clamp
#print axioms eSym_swap_in_context
end HermiteSVP.BKZ
