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

/-- Iterated normalized Gauss state: `step 0 s = normalize s`,
    `step (i+1) s = normalize (reduce (step i s))`. -/
def step : Nat → Pair → Pair
  | 0, s => normalize s
  | i + 1, s => normalize (reduce (step i s))

private theorem step_succ (i : Nat) (s : Pair) :
    step (i + 1) s = normalize (reduce (step i s)) := rfl

private theorem step_det_ne (i : Nat) (s : Pair) (hd : det s ≠ 0) : det (step i s) ≠ 0 := by
  induction i with
  | zero => exact normalize_det_ne s hd
  | succ i ih =>
    apply normalize_det_ne
    simpa only [reduce_det] using ih

private theorem step_sorted (i : Nat) (s : Pair) : norm (step i s).u ≤ norm (step i s).v := by
  cases i with
  | zero => exact normalize_sorted s
  | succ i => exact normalize_sorted _

private theorem step_dot_nonneg (i : Nat) (s : Pair) : 0 ≤ dot (step i s).u (step i s).v := by
  cases i with
  | zero => exact normalize_dot s
  | succ i => exact normalize_dot _

private theorem step_shift (i : Nat) (s : Pair) :
    step i (reduce (normalize s)) = step (i + 1) s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [step, ih]

/-- If `rounds fuel s ≥ k + 1`, none of the first `k` normalized states are finished. -/
private theorem rounds_not_finished (fuel k : Nat) (s : Pair)
    (h : k + 1 < rounds fuel s) : ¬finished (step k s) := by
  induction k generalizing fuel s with
  | zero =>
    cases fuel with
    | zero => simp [rounds] at h
    | succ fuel =>
      intro hf
      change finished (normalize s) at hf
      simp [rounds, hf] at h
  | succ k ih =>
    cases fuel with
    | zero => simp [rounds] at h
    | succ fuel =>
      by_cases hf : finished (normalize s)
      · simp [rounds, hf] at h
      · simp only [rounds, if_neg hf] at h
        have h' : k + 1 < rounds fuel (reduce (normalize s)) := by omega
        rw [← step_shift]
        exact ih fuel (reduce (normalize s)) h'

/-- When `step (i+1) s` is not finished, step `i` swapped: `norm (step (i+1) s).u < norm (step i s).u`
    and `norm (step (i+1) s).v = norm (step i s).u`. -/
private theorem step_swapped (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (h1 : ¬finished (step (i + 1) s)) :
    norm (reduce (step i s)).v < norm (step i s).u ∧
    norm (step (i + 1) s).u = norm (reduce (step i s)).v ∧
    norm (step (i + 1) s).v = norm (step i s).u := by
  have nz := step_det_ne i s hd
  have hlt : norm (reduce (step i s)).v < norm (step i s).u := by
    by_contra h
    exact h1 (stop_without_swap (step i s) nz (by omega))
  refine ⟨hlt, ?_, ?_⟩
  · change norm (normalize (reduce (step i s))).u = _
    rw [normalized_u, show (reduce (step i s)).u = (step i s).u from rfl, if_pos hlt]
  · change norm (normalize (reduce (step i s))).v = _
    rw [normalized_v, show (reduce (step i s)).u = (step i s).u from rfl, if_pos hlt]

private theorem step_quotient_lower (t : Pair) (hd : det t ≠ 0) :
    (2 * quotient t - 1) * norm t.u ≤ 2 * dot t.u t.v := by
  have hle := quotient_mul_le t hd
  have hdiv : 2 * (norm t.u / 2) ≤ norm t.u := by omega
  nlinarith

/-- If `step (i+1) s` and `step (i+2) s` are both not finished, then `quotient (step (i+1) s) ≥ 2`. -/
private theorem step_quotient_ge_two (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (h1 : ¬finished (step (i + 1) s)) (h2 : ¬finished (step (i + 2) s)) :
    2 ≤ quotient (step (i + 1) s) := by
  have nz0 := step_det_ne i s hd
  have nz1 := step_det_ne (i + 1) s hd
  have sw1 := step_swapped i s hd h1
  have sw2 := step_swapped (i + 1) s hd h2
  have angle1 : 2 * dot (step (i + 1) s).u (step (i + 1) s).v ≤ norm (step i s).u :=
    next_angle_bound (step i s) nz0
  have qpos := quotient_pos (step (i + 1) s) nz1 h1
  by_contra hlt
  have q1 : quotient (step (i + 1) s) = 1 := by omega
  have rn := reduce_norm (step (i + 1) s)
  rw [q1, sw1.2.2] at rn
  have hlt2 := sw2.1
  nlinarith

/-- For `q ≥ 3`: `N_i ≥ 6 * N_{i+1} + N_{i+2}`. -/
private theorem step_bound_q_ge_three (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (h1 : ¬finished (step (i + 1) s)) (h2 : ¬finished (step (i + 2) s))
    (hq : 3 ≤ quotient (step (i + 1) s)) :
    6 * norm (step (i + 1) s).u + norm (step (i + 2) s).u ≤ norm (step i s).u := by
  have nz1 := step_det_ne (i + 1) s hd
  have sw1 := step_swapped i s hd h1
  have sw2 := step_swapped (i + 1) s hd h2
  have rn := reduce_norm (step (i + 1) s)
  rw [sw1.2.2, ← sw2.2.1] at rn
  have ql := step_quotient_lower (step (i + 1) s) nz1
  have pos1 := norm_pos (step (i + 1) s) nz1
  set q := quotient (step (i + 1) s)
  have hqmul : q * ((2 * q - 1) * norm (step (i + 1) s).u) ≤ q * (2 * dot (step (i + 1) s).u (step (i + 1) s).v) :=
    mul_le_mul_of_nonneg_left ql (by omega)
  have hq6 : 6 ≤ q * q - q := by nlinarith
  have hq6n : 6 * norm (step (i + 1) s).u ≤ (q * q - q) * norm (step (i + 1) s).u :=
    mul_le_mul_of_nonneg_right hq6 pos1.le
  nlinarith

/-- For `q = 2` (when `step (i+1)` and `step (i+2)` are not finished):
    `N_i = 4 * N_{i+1} + N_{i+2} + 4 * d_{i+2}`! -/
private theorem step_identity_q_eq_two (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (h1 : ¬finished (step (i + 1) s)) (h2 : ¬finished (step (i + 2) s))
    (hq : quotient (step (i + 1) s) = 2) :
    norm (step i s).u =
      4 * norm (step (i + 1) s).u + norm (step (i + 2) s).u +
        4 * dot (step (i + 2) s).u (step (i + 2) s).v := by
  have nz0 := step_det_ne i s hd
  have sw1 := step_swapped i s hd h1
  have sw2 := step_swapped (i + 1) s hd h2
  have angle1 : 2 * dot (step (i + 1) s).u (step (i + 1) s).v ≤ norm (step i s).u :=
    next_angle_bound (step i s) nz0
  have rn := reduce_norm (step (i + 1) s)
  rw [hq, sw1.2.2, ← sw2.2.1] at rn
  have rd := reduced_dot (step (i + 1) s)
  rw [hq] at rd
  have d2eq : dot (step (i + 2) s).u (step (i + 2) s).v =
      |dot (step (i + 1) s).u (step (i + 1) s).v - 2 * norm (step (i + 1) s).u| := by
    change dot (normalize (reduce (step (i + 1) s))).u (normalize (reduce (step (i + 1) s))).v = _
    rw [normalized_dot, rd]
  have h2not : norm (step (i + 2) s).u < 2 * dot (step (i + 2) s).u (step (i + 2) s).v := by
    unfold finished at h2
    omega
  -- Prove `dot_1 - 2 * N_1 > 0` (otherwise `4 * d_2 ≤ 2 * N_2`, contradicting `h2not`):
  have hpos : 0 ≤ dot (step (i + 1) s).u (step (i + 1) s).v - 2 * norm (step (i + 1) s).u := by
    by_contra hneg
    have habs : dot (step (i + 2) s).u (step (i + 2) s).v =
        2 * norm (step (i + 1) s).u - dot (step (i + 1) s).u (step (i + 1) s).v := by
      rw [d2eq, abs_of_neg (by omega)]
      ring
    nlinarith
  have habs : dot (step (i + 2) s).u (step (i + 2) s).v =
      dot (step (i + 1) s).u (step (i + 1) s).v - 2 * norm (step (i + 1) s).u := by
    rw [d2eq, abs_of_nonneg hpos]
  nlinarith

/-- Exact Pell-norm lower bounds `pellN k` and `pellY k = 5 * pellN k - pellN (k - 1)`:
    `pellN 0 = 1, pellN 1 = 2, pellN 2 = 13, pellN (k+3) = 5 * pellN (k+2) + 5 * pellN (k+1) - pellN k`. -/
def pellN : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => 13
  | k + 3 => 5 * pellN (k + 2) + 5 * pellN (k + 1) - pellN k

def pellY : Nat → Int
  | 0 => 5
  | k + 1 => 5 * pellN (k + 1) - pellN k

private theorem pellN_step (k : Nat) :
    pellN (k + 3) = 5 * pellN (k + 2) + pellY (k + 1) := by
  simp [pellN, pellY]
  ring

private theorem pellY_step (k : Nat) :
    pellY (k + 3) = 24 * pellN (k + 2) + 5 * pellY (k + 1) := by
  simp [pellY, pellN]
  ring

private theorem pell_mono (k : Nat) : 0 < pellN k ∧ pellN k ≤ pellN (k + 1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have h2 := ih (m + 2) (by omega)
      simp only [pellN] at *
      omega

private theorem pell_ratio5 (k : Nat) : 5 * pellN k ≤ pellN (k + 1) ∨ k = 0 := by
  cases k with
  | zero => right; rfl
  | succ k =>
    left
    induction k with
    | zero => decide
    | succ k ih =>
      have hm := pell_mono k
      have hm1 := pell_mono (k + 1)
      have hpos : 0 < pellN k := hm.1
      have hle : pellN k ≤ pellN (k + 1) := hm.2
      change 5 * pellN (k + 2) ≤ pellN (k + 3)
      have hrec : pellN (k + 3) = 5 * pellN (k + 2) + 5 * pellN (k + 1) - pellN k := rfl
      omega

private theorem pell_ratio6 (k : Nat) : pellN (k + 3) ≤ 6 * pellN (k + 2) := by
  have h5 : 5 * pellN (k + 1) ≤ pellN (k + 2) := by
    rcases pell_ratio5 (k + 1) with h | h <;> [exact h; omega]
  have hpos : 0 < pellN k := (pell_mono k).1
  simp only [pellN]
  omega

private theorem pell_branch1_le (k : Nat) :
    pellN (k + 3) ≤ 6 * pellN (k + 2) + pellN (k + 1) ∧
    pellY (k + 3) ≤ 29 * pellN (k + 2) + 5 * pellN (k + 1) := by
  have h6 := pell_ratio6 k
  have hpos1 : 0 < pellN (k + 1) := (pell_mono (k + 1)).1
  have hpos0 : 0 < pellN k := (pell_mono k).1
  have hy : pellY (k + 3) = 5 * pellN (k + 3) - pellN (k + 2) := rfl
  rw [hy]
  constructor <;> omega

private theorem pell_branch3_le (k : Nat) :
    pellN (k + 3) ≤ 35 * pellN (k + 1) + 4 * pellN k ∧
    pellY (k + 3) ≤ 169 * pellN (k + 1) + 19 * pellN k := by
  cases k with
  | zero => decide
  | succ k =>
    have h6 : pellN (k + 3) ≤ 6 * pellN (k + 2) := pell_ratio6 k
    have h6n : pellN (k + 4) ≤ 6 * pellN (k + 3) := pell_ratio6 (k + 1)
    have hpos1 : 0 < pellN (k + 1) := (pell_mono (k + 1)).1
    have hpos2 : 0 < pellN (k + 2) := (pell_mono (k + 2)).1
    have h5 : 5 * pellN (k + 1) ≤ pellN (k + 2) := by
      rcases pell_ratio5 (k + 1) with h | h <;> [exact h; omega]
    have hrec : pellN (k + 4) = 5 * pellN (k + 3) + 5 * pellN (k + 2) - pellN (k + 1) := rfl
    have hy : pellY (k + 4) = 5 * pellN (k + 4) - pellN (k + 3) := rfl
    change pellN (k + 4) ≤ 35 * pellN (k + 2) + 4 * pellN (k + 1) ∧
      pellY (k + 4) ≤ 169 * pellN (k + 2) + 19 * pellN (k + 1)
    rw [hy, hrec]
    omega

/-- Core Pell lower bound: if `step i s, ..., step (i + k) s` are all not finished, then
    `pellN k ≤ norm (step i s).u` and (for `k ≥ 1`) `pellY k ≤ 5 * norm (step i s).u - norm (step (i + 1) s).u`. -/
private theorem pell_lower_bound (k : Nat) :
    ∀ i s, det s ≠ 0 →
      (∀ j ≤ k, ¬finished (step (i + j) s)) →
      pellN k ≤ norm (step i s).u ∧
      (k = 0 ∨ pellY k ≤ 5 * norm (step i s).u - norm (step (i + 1) s).u) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i s hd hnf
    match k with
    | 0 =>
      have pos := norm_pos (step i s) (step_det_ne i s hd)
      exact ⟨by simp [pellN]; omega, Or.inl rfl⟩
    | 1 =>
      have h1 : ¬finished (step (i + 1) s) := hnf 1 (by omega)
      have sw1 := step_swapped i s hd h1
      have pos1 := norm_pos (step (i + 1) s) (step_det_ne (i + 1) s hd)
      have hlt : norm (step (i + 1) s).u < norm (step i s).u := by rw [sw1.2.1]; exact sw1.1
      exact ⟨by simp [pellN]; omega, Or.inr (by simp [pellY, pellN]; omega)⟩
    | 2 =>
      have h1 : ¬finished (step (i + 1) s) := hnf 1 (by omega)
      have h2 : ¬finished (step (i + 2) s) := hnf 2 (by omega)
      have sw1 := step_swapped i s hd h1
      have sw2 := step_swapped (i + 1) s hd h2
      have pos2 := norm_pos (step (i + 2) s) (step_det_ne (i + 2) s hd)
      have hlt2 : norm (step (i + 2) s).u < norm (step (i + 1) s).u := by rw [sw2.2.1]; exact sw2.1
      have hq2 := step_quotient_ge_two i s hd h1 h2
      by_cases hq3 : 3 ≤ quotient (step (i + 1) s)
      · have hb := step_bound_q_ge_three i s hd h1 h2 hq3
        exact ⟨by simp [pellN]; omega, Or.inr (by simp [pellY, pellN]; omega)⟩
      · have hqeq : quotient (step (i + 1) s) = 2 := by omega
        have hid := step_identity_q_eq_two i s hd h1 h2 hqeq
        have h2not : norm (step (i + 2) s).u < 2 * dot (step (i + 2) s).u (step (i + 2) s).v := by
          unfold finished at h2; omega
        exact ⟨by simp [pellN]; omega, Or.inr (by simp [pellY, pellN]; omega)⟩
    | m + 3 =>
      have h1 : ¬finished (step (i + 1) s) := hnf 1 (by omega)
      have h2 : ¬finished (step (i + 2) s) := hnf 2 (by omega)
      have h3 : ¬finished (step (i + 3) s) := hnf 3 (by omega)
      have ih1 := ih (m + 2) (by omega) (i + 1) s hd (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hnf (j + 1) (by omega))
      have ih2 := ih (m + 1) (by omega) (i + 2) s hd (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 2 j] using hnf (j + 2) (by omega))
      have ih3 := ih m (by omega) (i + 3) s hd (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 3 j] using hnf (j + 3) (by omega))
      have hN1 : pellN (m + 2) ≤ norm (step (i + 1) s).u := ih1.1
      have hN2 : pellN (m + 1) ≤ norm (step (i + 2) s).u := ih2.1
      have hN3 : pellN m ≤ norm (step (i + 3) s).u := ih3.1
      have hY2 : pellY (m + 1) ≤ 5 * norm (step (i + 2) s).u - norm (step (i + 3) s).u := by
        rcases ih2.2 with h | h
        · omega
        · exact h
      have hq1_ge2 := step_quotient_ge_two i s hd h1 h2
      by_cases hq1_ge3 : 3 ≤ quotient (step (i + 1) s)
      · -- Branch 1: q_1 ≥ 3
        have hb := step_bound_q_ge_three i s hd h1 h2 hq1_ge3
        have hbr := pell_branch1_le m
        exact ⟨by omega, Or.inr (by omega)⟩
      · -- q_1 = 2
        have hq1_eq2 : quotient (step (i + 1) s) = 2 := by omega
        have hid1 := step_identity_q_eq_two i s hd h1 h2 hq1_eq2
        have hq2_ge2 : 2 ≤ quotient (step (i + 2) s) := by
          have := step_quotient_ge_two (i + 1) s hd h2 h3
          simpa [Nat.add_assoc] using this
        by_cases hq2_ge3 : 3 ≤ quotient (step (i + 2) s)
        · -- Branch 3: q_1 = 2, q_2 ≥ 3
          have hb2 := step_bound_q_ge_three (i + 1) s hd h2 h3 hq2_ge3
          have nz2 := step_det_ne (i + 2) s hd
          have ql2 := step_quotient_lower (step (i + 2) s) nz2
          have pos2 := norm_pos (step (i + 2) s) nz2
          have hd2 : 5 * norm (step (i + 2) s).u ≤ 2 * dot (step (i + 2) s).u (step (i + 2) s).v := by
            have h5 : 5 ≤ 2 * quotient (step (i + 2) s) - 1 := by omega
            have h5n : 5 * norm (step (i + 2) s).u ≤
                (2 * quotient (step (i + 2) s) - 1) * norm (step (i + 2) s).u :=
              mul_le_mul_of_nonneg_right h5 pos2.le
            omega
          have hbr := pell_branch3_le m
          have hN0_ge : 4 * norm (step (i + 1) s).u + 11 * norm (step (i + 2) s).u ≤ norm (step i s).u := by
            omega
          have hN1_ge : 6 * norm (step (i + 2) s).u + norm (step (i + 3) s).u ≤ norm (step (i + 1) s).u := by
            simpa [Nat.add_assoc] using hb2
          exact ⟨by omega, Or.inr (by omega)⟩
        · -- Branch 2: q_1 = 2, q_2 = 2
          have hq2_eq2 : quotient (step (i + 2) s) = 2 := by omega
          have sw2 := step_swapped (i + 1) s hd h2
          have sw3 := step_swapped (i + 2) s hd h3
          have rn2 := reduce_norm (step (i + 2) s)
          have h22 : norm (step (i + 2) s).v = norm (step (i + 1) s).u := by
            simpa [Nat.add_assoc] using sw2.2.2
          have h31 : norm (step (i + 3) s).u = norm (reduce (step (i + 2) s)).v := by
            simpa [Nat.add_assoc] using sw3.2.1
          rw [hq2_eq2, h22, ← h31] at rn2
          have hN0 : norm (step i s).u =
              5 * norm (step (i + 1) s).u + (5 * norm (step (i + 2) s).u - norm (step (i + 3) s).u) := by
            nlinarith
          have hps := pellN_step m
          have hys := pellY_step m
          exact ⟨by omega, Or.inr (by omega)⟩

/-- Using `norm (normalize s).v < 2^35` together with the exact Pell lower bound `pellN`:
    every eligible dim-2 basis takes at most 15 rounds! -/
theorem rounds_bounded_sharp (fuel : Nat) (s : Pair) (nonzero : det s ≠ 0)
    (hnu : norm s.u < 2 ^ 35) (hnv : norm s.v < 2 ^ 35) : rounds fuel s ≤ 15 := by
  by_contra hgt
  have hr : 16 ≤ rounds fuel s := by omega
  have hnf : ∀ j ≤ 14, ¬finished (step (0 + j) s) := fun j hj => by
    simp only [Nat.zero_add]
    exact rounds_not_finished fuel j s (by omega)
  have hb0 := pell_lower_bound 14 0 s nonzero hnf
  have hb1 := pell_lower_bound 13 1 s nonzero (fun j hj => by
    have := hnf (j + 1) (by omega)
    simpa [Nat.zero_add, Nat.add_comm 1 j] using this)
  have hb2 := pell_lower_bound 12 2 s nonzero (fun j hj => by
    have := hnf (j + 2) (by omega)
    simpa [Nat.zero_add, Nat.add_comm 2 j] using this)
  have hN0 : 19577194573 ≤ norm (step 0 s).u := by
    have hval : pellN 14 = 19577194573 := by decide
    rw [← hval]; exact hb0.1
  have hN1 : 3358915562 ≤ norm (step 1 s).u := by
    have hval : pellN 13 = 3358915562 := by decide
    rw [← hval]; exact hb1.1
  have hN2 : 576298801 ≤ norm (step 2 s).u := by
    have hval : pellN 12 = 576298801 := by decide
    rw [← hval]; exact hb2.1
  have hv0_lt : norm (step 0 s).v < 2 ^ 35 := by
    change norm (normalize s).v < 2 ^ 35
    rw [normalized_v]
    split <;> omega
  have h0nf : ¬finished (step 0 s) := by simpa using hnf 0 (by omega)
  have h1nf : ¬finished (step 1 s) := by simpa using hnf 1 (by omega)
  have h2nf : ¬finished (step 2 s) := by simpa using hnf 2 (by omega)
  have nz0 := step_det_ne 0 s nonzero
  have sw1 := step_swapped 0 s nonzero h1nf
  have q0_pos := quotient_pos (step 0 s) nz0 h0nf
  have rn0 := reduce_norm (step 0 s)
  rw [← sw1.2.1] at rn0
  by_cases hq0 : 2 ≤ quotient (step 0 s)
  · -- q_0 ≥ 2 => norm(v_0) ≥ 2 * N_0 + N_1
    have ql0 := step_quotient_lower (step 0 s) nz0
    have pos0 := norm_pos (step 0 s) nz0
    set q0 := quotient (step 0 s)
    have hqmul : q0 * ((2 * q0 - 1) * norm (step 0 s).u) ≤
        q0 * (2 * dot (step 0 s).u (step 0 s).v) :=
      mul_le_mul_of_nonneg_left ql0 (by omega)
    have hq2 : 2 ≤ q0 * q0 - q0 := by nlinarith
    have hq2n : 2 * norm (step 0 s).u ≤ (q0 * q0 - q0) * norm (step 0 s).u :=
      mul_le_mul_of_nonneg_right hq2 pos0.le
    nlinarith
  · -- q_0 = 1 => norm(v_0) = N_0 + N_1 + 2 * d_1
    have hq0_eq1 : quotient (step 0 s) = 1 := by omega
    rw [hq0_eq1] at rn0
    have rd0 := reduced_dot (step 0 s)
    rw [hq0_eq1] at rd0
    have d1eq : dot (step 1 s).u (step 1 s).v =
        |dot (step 0 s).u (step 0 s).v - norm (step 0 s).u| := by
      change dot (normalize (reduce (step 0 s))).u (normalize (reduce (step 0 s))).v = _
      rw [normalized_dot, rd0, one_mul]
    have h1not : norm (step 1 s).u < 2 * dot (step 1 s).u (step 1 s).v := by
      unfold finished at h1nf; omega
    have hord0 : norm (step 0 s).u ≤ norm (step 0 s).v := step_sorted 0 s
    -- Must have `dot_0 - N_0 ≥ 0`, otherwise `norm(v_0) = N_0 + N_1 - 2 d_1 < N_0`, contradicting `hord0`:
    have hd0_ge : 0 ≤ dot (step 0 s).u (step 0 s).v - norm (step 0 s).u := by
      by_contra hneg
      have habs : dot (step 1 s).u (step 1 s).v =
          norm (step 0 s).u - dot (step 0 s).u (step 0 s).v := by
        rw [d1eq, abs_of_neg (by omega)]; ring
      nlinarith
    have habs : dot (step 1 s).u (step 1 s).v =
        dot (step 0 s).u (step 0 s).v - norm (step 0 s).u := by
      rw [d1eq, abs_of_nonneg hd0_ge]
    have hv0_eq : norm (step 0 s).v =
        norm (step 0 s).u + norm (step 1 s).u + 2 * dot (step 1 s).u (step 1 s).v := by
      nlinarith
    have hq1_ge2 : 2 ≤ quotient (step 1 s) := by
      simpa using step_quotient_ge_two 0 s nonzero h1nf h2nf
    by_cases hq1_ge3 : 3 ≤ quotient (step 1 s)
    · have hb := step_bound_q_ge_three 0 s nonzero h1nf h2nf hq1_ge3
      have nz1 := step_det_ne 1 s nonzero
      have ql1 := step_quotient_lower (step 1 s) nz1
      have pos1 := norm_pos (step 1 s) nz1
      have h5 : 5 ≤ 2 * quotient (step 1 s) - 1 := by omega
      have h5n : 5 * norm (step 1 s).u ≤ (2 * quotient (step 1 s) - 1) * norm (step 1 s).u :=
        mul_le_mul_of_nonneg_right h5 pos1.le
      have hb' : 6 * norm (step 1 s).u + norm (step 2 s).u ≤ norm (step 0 s).u := by
        simpa using hb
      omega
    · have hq1_eq2 : quotient (step 1 s) = 2 := by omega
      have sw2 := step_swapped 1 s nonzero h2nf
      have rn1 := reduce_norm (step 1 s)
      have h1v : norm (step 1 s).v = norm (step 0 s).u := by simpa using sw1.2.2
      have h2u : norm (step 2 s).u = norm (reduce (step 1 s)).v := by simpa using sw2.2.1
      rw [hq1_eq2, h1v, ← h2u] at rn1
      have hlt2 : norm (step 2 s).u < norm (step 1 s).u := by rw [h2u]; exact sw2.1
      nlinarith

end Iterations
end HermiteSVP.Gauss
