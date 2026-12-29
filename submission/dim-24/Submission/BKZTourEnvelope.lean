import Submission.BKZTourMath
namespace HermiteSVP.Gen
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

def bkzCdiv (x d : Nat) : Nat := (x+d-1)/d

theorem bkzCdiv_spec (x d : Nat) (hd : 0<d) : x ≤ d*bkzCdiv x d := by
  have h := Nat.div_add_mod (x+d-1) d
  have hm := Nat.mod_lt (x+d-1) hd
  unfold bkzCdiv
  omega

theorem rankLog_mono_volume {k l j : Nat} {B E : Fin k → Fin k → Int}
    (hj : j ≤ k) (hd : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hl : volSq E l = volSq B l) (hv : volSq E j ≤ volSq B j) :
    rankLog E l j ≤ rankLog B l j := by
  have hlog := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (volSq_pos hj he)) (Set.mem_Ioi.mpr (volSq_pos hj hd)) hv
  unfold rankLog
  rw [hl]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hlog _) (by norm_num)) (Real.log_pos (by norm_num)).le

theorem rankLog_int_step {k l a q : Nat} {B E : Fin k → Fin k → Int} {U V L : Nat}
    (hl : l ≤ k) (hq : 2 ≤ q) (hp : a+q ≤ l)
    (hd : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hvol : volSq E l = volSq B l)
    {c : ℝ} (hc : 0<c)
    (hstep : volSq E (a+1) ≤ volSq B a*c*(volSq B (a+q)/volSq B a)^((1:ℝ)/q))
    (hU : rankLog B l a ≤ U) (hV : rankLog B l (a+q) ≤ V)
    (hL : Real.log c*128/Real.log 2 ≤ L) :
    rankLog E l (a+1) ≤ (bkzCdiv ((q-1)*U+V) q+L : Nat) := by
  have hs := rankLog_step hl hq hp hd he hvol hc hstep
  have hqR : (0 : ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq1 : (0 : ℝ) ≤ (q : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤q by omega))
  have ha := mul_le_mul_of_nonneg_left hU hq1
  have hb := mul_le_mul_of_nonneg_left hL hqR.le
  have hdiv : (((q-1)*U+V : Nat) : ℝ) ≤ (q : ℝ)*((bkzCdiv ((q-1)*U+V) q : Nat) : ℝ) := by
    exact_mod_cast bkzCdiv_spec ((q-1)*U+V) q (by omega)
  push_cast [Nat.cast_sub (show 1≤q by omega)] at hdiv ⊢
  apply le_of_mul_le_mul_left _ hqR
  linarith

/-- In a left-to-right tour, retain the bounds already established on the
left and the old-tour bounds on the untouched right. The middle of the
insertion block need not preserve its volume. -/
theorem rankLog_tour_step {k l a q : Nat} {B E : Fin k → Fin k → Int}
    {U V : Nat → Nat} {L : Nat}
    (hl : l ≤ k) (hq : 2≤q) (hp : a+q≤l)
    (hd : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hvol : volSq E l = volSq B l)
    (hleft : ∀ j≤a, volSq E j ≤ volSq B j)
    (hright : ∀ j, a+q≤j → j≤l → volSq E j ≤ volSq B j)
    (hU : ∀ j, a+q≤j → j≤l → rankLog B l j ≤ U j)
    (hV : ∀ j≤a, rankLog B l j ≤ V j)
    {c : ℝ} (hc : 0<c)
    (hstep : volSq E (a+1) ≤ volSq B a*c*(volSq B (a+q)/volSq B a)^((1:ℝ)/q))
    (hL : Real.log c*128/Real.log 2 ≤ L)
    (hrec : V (a+1) = bkzCdiv ((q-1)*V a+U (a+q)) q+L) :
    (∀ j≤a+1, rankLog E l j ≤ V j) ∧
    (∀ j, a+q≤j → j≤l → rankLog E l j ≤ U j) := by
  constructor
  · intro j hj
    by_cases h : j=a+1
    · subst j
      rw [hrec]
      exact rankLog_int_step hl hq hp hd he hvol hc hstep (hV a le_rfl) (hU _ le_rfl hp) hL
    · exact (rankLog_mono_volume (by omega) hd he hvol (hleft j (by omega))).trans (hV j (by omega))
  · intro j hj hjl
    exact (rankLog_mono_volume (by omega) hd he hvol (hright j hj hjl)).trans (hU j hj hjl)

#print axioms rankLog_tour_step
end HermiteSVP.Gen
