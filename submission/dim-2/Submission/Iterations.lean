import Submission.Gauss

namespace HermiteSVP.Gauss
namespace Iterations

private theorem dot_swap (s : Pair) : dot (swap s).u (swap s).v = dot s.u s.v := by
  simp [swap, dot]; ring

private theorem normalized_dot (s : Pair) : dot (normalize s).u (normalize s).v = |dot s.u s.v| := by
  have sorted_dot : dot (sorted s).u (sorted s).v = dot s.u s.v := by
    unfold sorted
    split
    · exact dot_swap s
    · rfl
  by_cases sign : dot s.u s.v < 0
  · simp [normalize, sorted_dot, sign, flip, dot_neg, abs_of_neg sign]
  · simp [normalize, sorted_dot, sign, abs_of_nonneg (by omega : 0 ≤ dot s.u s.v)]

private theorem normalized_u (s : Pair) :
    norm (normalize s).u = if norm s.v < norm s.u then norm s.v else norm s.u := by
  unfold normalize
  dsimp only
  split
  all_goals
    change norm (sorted s).u = _
    unfold sorted
    split <;> rfl

private theorem normalized_v (s : Pair) :
    norm (normalize s).v = if norm s.v < norm s.u then norm s.u else norm s.v := by
  unfold normalize
  dsimp only
  split
  · change norm (neg (sorted s).v) = _
    rw [norm_neg]
    unfold sorted
    split <;> rfl
  · change norm (sorted s).v = _
    unfold sorted
    split <;> rfl

private theorem reduced_dot (s : Pair) :
    dot (reduce s).u (reduce s).v = dot s.u s.v - quotient s * norm s.u := by
  simp [reduce, dot, Gauss.norm]
  ring

/-- The exact integer quotient rounds the projection to the nearest integer. -/
theorem centered (s : Pair) (nonzero : det s ≠ 0) :
    -(norm s.u) ≤ 2 * dot (reduce s).u (reduce s).v ∧
      2 * dot (reduce s).u (reduce s).v ≤ norm s.u := by
  have positive := norm_pos s nonzero
  have below := quotient_mul_le s nonzero
  have above : dot s.u s.v + norm s.u / 2 < (quotient s + 1) * norm s.u := by
    apply (Int.ediv_lt_iff_lt_mul positive).mp
    change quotient s < quotient s + 1
    omega
  rw [add_mul, one_mul] at above
  rw [reduced_dot]
  omega

private theorem next_angle_bound (s : Pair) (nonzero : det s ≠ 0) :
    2 * dot (normalize (reduce s)).u (normalize (reduce s)).v ≤ norm s.u := by
  have limits := centered s nonzero
  rw [normalized_dot]
  by_cases sign : 0 ≤ dot (reduce s).u (reduce s).v
  · rw [abs_of_nonneg sign]; exact limits.2
  · rw [abs_of_neg (by omega)]; omega

private theorem stop_without_swap (s : Pair) (nonzero : det s ≠ 0)
    (order : norm s.u ≤ norm (reduce s).v) : finished (normalize (reduce s)) := by
  have angle := next_angle_bound s nonzero
  unfold finished
  rw [normalized_u, show (reduce s).u = s.u from rfl, if_neg (by omega)]
  exact angle

/-- Unless one of the next two normalized rounds stops, the shorter vector's
squared norm falls by a factor of at least two in the first reduction. -/
theorem halves (s : Pair) (nonzero : det s ≠ 0)
    (first : ¬finished (normalize (reduce s)))
    (second : ¬finished (normalize (reduce (normalize (reduce s))))) :
    2 * norm (normalize (reduce s)).u ≤ norm s.u := by
  let t := normalize (reduce s)
  have nz0 : det (reduce s) ≠ 0 := by simpa only [reduce_det] using nonzero
  have nz : det t ≠ 0 := normalize_det_ne _ nz0
  have angle : 2 * dot t.u t.v ≤ norm s.u := next_angle_bound s nonzero
  have swapped : norm (reduce s).v < norm s.u := by
    by_contra h
    exact first (stop_without_swap s nonzero (by omega))
  have other : norm t.v = norm s.u := by
    dsimp only [t]
    rw [normalized_v, show (reduce s).u = s.u from rfl, if_pos swapped]
  by_contra notHalf
  change ¬2 * norm t.u ≤ norm s.u at notHalf
  have tpositive := norm_pos t nz
  have projectionSmall : dot t.u t.v < norm t.u := by omega
  have qpos := quotient_pos t nz first
  have qle : quotient t ≤ 1 := by
    unfold quotient
    apply (Int.ediv_le_iff_le_mul tpositive).mpr
    omega
  have qone : quotient t = 1 := by omega
  have remain : norm t.u ≤ norm (reduce t).v := by
    rw [reduce_norm, qone, other]
    nlinarith
  exact second (stop_without_swap t nz remain)

private theorem rounds_stopped (fuel : Nat) (s : Pair) (done : finished (normalize s)) :
    rounds fuel s ≤ 1 := by
  cases fuel with
  | zero => simp [rounds]
  | succ fuel => simp [rounds, done]

private theorem rounds_next_stopped (fuel : Nat) (s : Pair)
    (done : finished (normalize (reduce (normalize s)))) : rounds fuel s ≤ 2 := by
  cases fuel with
  | zero => simp [rounds]
  | succ fuel =>
    by_cases now : finished (normalize s)
    · simp [rounds, now]
    · have tail := rounds_stopped fuel (reduce (normalize s)) done
      simp only [rounds, if_neg now]
      omega

/-- Every nonterminal round consumes one bit of shorter squared norm, apart
from at most two final rounds. This applies to every fuel amount. -/
theorem rounds_power (m fuel : Nat) (s : Pair) (nonzero : det s ≠ 0)
    (bound : norm (normalize s).u < (2 : Int)^m) : rounds fuel s ≤ m+2 := by
  induction m generalizing fuel s with
  | zero =>
    have pos := norm_pos (normalize s) (normalize_det_ne s nonzero)
    norm_num only [pow_zero] at bound
    omega
  | succ m ih =>
    cases fuel with
    | zero => simp [rounds]
    | succ fuel =>
      by_cases now : finished (normalize s)
      · simp only [rounds, if_pos now]
        omega
      · rw [rounds, if_neg now]
        let child := reduce (normalize s)
        by_cases nextDone : finished (normalize child)
        · have tail := rounds_stopped fuel child nextDone
          change 1 + rounds fuel child ≤ (m + 1) + 2
          omega
        · by_cases lastDone : finished (normalize (reduce (normalize child)))
          · have tail := rounds_next_stopped fuel child lastDone
            change 1 + rounds fuel child ≤ (m + 1) + 2
            omega
          · have nz : det (normalize s) ≠ 0 := normalize_det_ne s nonzero
            have drop : 2 * norm (normalize child).u ≤ norm (normalize s).u :=
              halves (normalize s) nz nextDone lastDone
            have smaller : norm (normalize child).u < (2 : Int)^m := by
              rw [pow_succ] at bound
              nlinarith
            have childNonzero : det child ≠ 0 := by
              dsimp only [child]
              simpa only [reduce_det] using nz
            have tail := ih fuel child childNonzero smaller
            change 1 + rounds fuel child ≤ (m + 1) + 2
            omega

/-- Every eligible dimension-two initial basis stays below this squared-norm
budget, so 108 rounds suffice independently of the abstract fuel. -/
theorem rounds_bounded (fuel : Nat) (s : Pair) (nonzero : det s ≠ 0)
    (bounded : Bounded s) : rounds fuel s ≤ 108 := by
  have normalized := normalize_bounded s bounded
  have small := (norm_bounds (normalize s) normalized).2.1
  have result := rounds_power 36 fuel s nonzero small
  omega

/-- A bounded input needs at most 36 norm-halving rounds and two final rounds. -/
theorem rounds_bounded_sharp (fuel : Nat) (s : Pair) (nonzero : det s ≠ 0)
    (bounded : Bounded s) : rounds fuel s ≤ 38 := by
  have normalized := normalize_bounded s bounded
  have small := (norm_bounds (normalize s) normalized).2.1
  exact rounds_power 36 fuel s nonzero small

end Iterations
end HermiteSVP.Gauss
