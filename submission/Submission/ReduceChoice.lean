import Submission.ReduceMath

namespace HermiteSVP.PlanarReduction

def norm2 (a : Point) : Int := a.x*a.x + a.y*a.y

def shorter (a b : Point) : Point := if norm2 b < norm2 a then b else a

def plus (a b : Point) : Point := ⟨a.x+b.x,a.y+b.y⟩

def minus (a b : Point) : Point := ⟨a.x-b.x,a.y-b.y⟩

def chosen (q r : Point) := shorter (shorter (shorter q r) (plus r q)) (minus r q)

private def dot (q r : Point) := q.x*r.x + q.y*r.y

private theorem norm_vector (a : Point) : squaredNorm a.vector = norm2 a := by
  simp [squaredNorm, Point.vector, Fin.sum_univ_two, norm2, pow_two]

private theorem norm_nonneg (a : Point) : 0 ≤ norm2 a := by
  unfold norm2; nlinarith [sq_nonneg a.x, sq_nonneg a.y]

private theorem shorter_le (a b : Point) : norm2 (shorter a b) ≤ norm2 a ∧ norm2 (shorter a b) ≤ norm2 b := by
  by_cases h : norm2 b < norm2 a
  · simp [shorter,h,h.le]
  · simp [shorter,h, le_of_not_gt h]

/-- The three adjacent possible multiples include a centered dot product when
 `2*|c| ≤ 3*a`. Equal norms are allowed. -/
private theorem centered {a c : Int} (hc : 2*|c| ≤ 3*a) :
    2*|c| ≤ a ∨ 2*|c+a| ≤ a ∨ 2*|c-a| ≤ a := by
  simp only [abs_eq_max_neg, max_def] at *
  split_ifs at * <;> omega

/-- Multiplying the dot product by its pivot gives the projection identity,
 bounding its signed projection in units of the squared column length. -/
private theorem dot_bound {s t z w d : Int} (hs : 0 < |s|) (ht : |t| ≤ |s|)
    (hz : 2*|z| ≤ |s|) (hd : |s*w - t*z| = d) (hbig : d < s*s + t*t) :
    2*|s*z + t*w| ≤ 3*(s*s+t*t) := by
  let a := s*s+t*t
  have ha : 0 ≤ a := by dsimp [a]; nlinarith [sq_nonneg s, sq_nonneg t]
  have htri : |s| * |s*z + t*w| ≤ a * |z| + |s| *d := by
    calc |s| * |s*z + t*w| = |a*z + t*(s*w - t*z)| := by rw [← abs_mul]; dsimp [a]; ring_nf
         _ ≤ |a*z| + |t*(s*w - t*z)| := abs_add_le _ _
         _ ≤ a*|z| + |s| *d := by rw [abs_mul, abs_of_nonneg ha, abs_mul, hd]; gcongr; linarith [abs_nonneg (s*w-t*z)]
  have bound := mul_le_mul_of_nonneg_left hz ha
  have hh : d < a := hbig
  have hscaled := mul_lt_mul_of_pos_left hh hs
  by_contra! bad
  change 3 * a < 2 * |s*z+t*w| at bad
  nlinarith [mul_lt_mul_of_pos_left bad hs]

/-- A column with centered dot product has norm at most `a/4+d²/a`.
 The lower and upper bounds on `a/d` give the required Hermite factor. -/
private theorem centered_norm {q s : Point} {d : Int} (hc : 2*|dot q s| ≤ norm2 q)
    (hd : |cross q s| = d) (ha : 25*d < 18*norm2 q) (upper : 2*norm2 q ≤ 9*d) :
    18*norm2 s ≤ 25*d := by
  let a := norm2 q
  have dpos : 0 < d := by have := norm_nonneg q; omega
  have apos : 0 < a := by dsimp [a]; omega
  have crosssq : (cross q s)^2 = d^2 := by rw [← hd, sq_abs]
  have lal : a * norm2 s = (dot q s)^2 + d^2 := by rw [← crosssq]; dsimp [a, norm2, dot, cross]; ring
  have cc := pow_le_pow_left₀ (show 0 ≤ 2*|dot q s| by positivity) hc 2
  rw [mul_pow, sq_abs] at cc
  have upper' : 0 ≤ 9*d - 2*a := by dsimp [a]; omega
  have lower' : 0 ≤ 3*a - 4*d := by dsimp [a]; omega
  by_contra! bad
  have err := mul_lt_mul_of_pos_left bad apos
  change 2^2 * (dot q s)^2 ≤ a^2 at cc
  nlinarith [mul_nonneg upper' lower']

private theorem choose_mem {B : Basis 2} {q r : Point} (hq : InLattice B q.vector)
    (hr : InLattice B r.vector) : InLattice B (chosen q r).vector := by
  obtain ⟨v, hv⟩ := hq
  obtain ⟨w, hw⟩ := hr
  have hp : InLattice B (plus r q).vector := by
    refine ⟨fun j => w j + v j, fun i => ?_⟩
    have e : (plus r q).vector i = r.vector i + q.vector i := by fin_cases i <;> rfl
    rw [e, hv, hw]; simp only [Fin.sum_univ_two]; ring
  have hm : InLattice B (minus r q).vector := by
    refine ⟨fun j => w j - v j, fun i => ?_⟩
    have e : (minus r q).vector i = r.vector i - q.vector i := by fin_cases i <;> rfl
    rw [e, hv, hw]; simp only [Fin.sum_univ_two]; ring
  have step (a b : Point) (ha : InLattice B a.vector) (hb : InLattice B b.vector) : InLattice B (shorter a b).vector := by
    unfold shorter; split <;> assumption
  exact step _ _ (step _ _ (step _ _ ⟨v,hv⟩ ⟨w,hw⟩) hp) hm

/-- After the dominant-coordinate reduction stops, the shortest of four
 explicit lattice vectors has squared norm at most `25/18` times the area. -/
theorem chosen_short {B : Basis 2} {p q : Point} (v : Valid B p q) (halt : ¬ Shrinks p q) :
    ScaledShortVector 5 6 B (chosen q (remainder p q)).vector := by
  let r := remainder p q
  let d := |B.det|
  let a := norm2 q
  let c := dot q r
  have dpos : 0 < d := abs_pos.mpr v.fullRank
  have he : cross q r = -cross p q := by simp [cross, r, remainder]; ring
  have det : |cross q r| = d := by rw [he, abs_neg, v.determinant]
  have hq := stopped_short v halt
  have ag : 2*a ≤ 9*d := by
    have hs := hq.2.2
    change (2:Int)^4 * squaredNorm q.vector^2 ≤ 3^4*2^2*B.det^2 at hs
    rw [norm_vector, ← sq_abs B.det] at hs
    have na : 0 ≤ a := norm_nonneg q
    change (2:Int)^4 * a^2 ≤ 3^4*2^2*d^2 at hs
    by_contra! hbad
    have := mul_pos (show 0 < 2*a - 9*d by omega) (show 0 < 2*a + 9*d by omega)
    nlinarith
  let out := chosen q r
  have bestQ : norm2 out ≤ norm2 q := ((shorter_le _ _).1.trans (shorter_le _ _).1).trans (shorter_le _ _).1
  have bestR : norm2 out ≤ norm2 r := ((shorter_le _ _).1.trans (shorter_le _ _).1).trans (shorter_le _ _).2
  have bestPlus : norm2 out ≤ norm2 (plus r q) := (shorter_le _ _).1.trans (shorter_le _ _).2
  have bestMinus : norm2 out ≤ norm2 (minus r q) := (shorter_le _ _).2
  have hb : 18*norm2 out ≤ 25*d := by
    by_cases small : 18*a ≤ 25*d
    · exact (mul_le_mul_of_nonneg_left bestQ (by decide)).trans small
    · have large : 25*d < 18*a := lt_of_not_ge small
      have hm := magnitude_pos v
      have big : d < a := by omega
      have hc : 2*|c| ≤ 3*a := by
        by_cases dom : |q.y| ≤ |q.x|
        · have mag : magnitude q = |q.x| := max_eq_left dom
          have nz : q.x ≠ 0 := abs_pos.mp (mag ▸ hm)
          have eq : 2*|r.x| ≤ |q.x| := by simpa [r, remainder, quotient, dom] using nearest_error p.x q.x nz
          exact dot_bound (abs_pos.mpr nz) dom eq det big
        · have dom' := le_of_not_ge dom
          have mag : magnitude q = |q.y| := max_eq_right dom'
          have nz : q.y ≠ 0 := abs_pos.mp (mag ▸ hm)
          have eq : 2*|r.y| ≤ |q.y| := by simpa [r, remainder, quotient, dom] using nearest_error p.y q.y nz
          have swapped : |q.y*r.x - q.x*r.y| = d := by simpa [cross, abs_sub_comm] using det
          have big' : d < q.y*q.y+q.x*q.x := by simpa [a,norm2,add_comm] using big
          simpa [a,c,norm2,dot,add_comm] using dot_bound (abs_pos.mpr nz) dom' eq swapped big'
      rcases centered hc with z | zp | zm
      · exact (mul_le_mul_of_nonneg_left bestR (by decide)).trans (centered_norm z det large ag)
      · have dz : dot q (plus r q) = c + a := by dsimp [dot,plus,c,a,norm2]; ring
        have ez : cross q (plus r q) = cross q r := by dsimp [cross,plus]; ring
        exact (mul_le_mul_of_nonneg_left bestPlus (by decide)).trans (centered_norm (dz ▸ zp) (ez ▸ det) large ag)
      · have dz : dot q (minus r q) = c - a := by dsimp [dot,minus,c,a,norm2]; ring
        have ez : cross q (minus r q) = cross q r := by dsimp [cross,minus]; ring
        exact (mul_le_mul_of_nonneg_left bestMinus (by decide)).trans (centered_norm (dz ▸ zm) (ez ▸ det) large ag)
  have memr : InLattice B r.vector := by
    obtain ⟨cv, hv⟩ := v.p_mem
    obtain ⟨cw, hw⟩ := v.q_mem
    refine ⟨fun j => cv j - quotient p q * cw j, fun i => ?_⟩
    have e : r.vector i = p.vector i - quotient p q * q.vector i := by fin_cases i <;> rfl
    rw [e, hv, hw]; simp only [Fin.sum_univ_two]; ring
  have nez (u : Point) (hu : cross q u = cross q r) : u.vector ≠ 0 := by
    intro hz
    have hx : u.x = 0 := congrFun hz 0
    have hy : u.y = 0 := congrFun hz 1
    have : d = 0 := by rw [← det, ← hu]; simp [cross, hx, hy]
    omega
  have nzr := nez r rfl
  have nzp := nez (plus r q) (by dsimp [cross,plus]; ring)
  have nzm := nez (minus r q) (by dsimp [cross,minus]; ring)
  have step (a b : Point) (ha : a.vector ≠ 0) (hb : b.vector ≠ 0) : (shorter a b).vector ≠ 0 := by
    unfold shorter; split <;> assumption
  refine ⟨step _ _ (step _ _ (step _ _ hq.1 nzr) nzp) nzm, choose_mem v.q_mem memr, ?_⟩
  have ns := norm_nonneg out
  have hh := pow_le_pow_left₀ (show 0 ≤ 18*norm2 out by omega) hb 2
  change (6:Int)^4 * squaredNorm out.vector^2 ≤ 5^4 * 2^2 * B.det^2
  rw [norm_vector, ← sq_abs B.det]; change (6:Int)^4 * norm2 out^2 ≤ 5^4 * 2^2 * d^2
  rw [mul_pow, mul_pow] at hh; norm_num at hh ⊢; linarith

end HermiteSVP.PlanarReduction
