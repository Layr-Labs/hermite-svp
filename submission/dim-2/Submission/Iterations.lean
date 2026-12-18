import Submission.Gauss

namespace HermiteSVP.Gauss
namespace Iterations

/-- Iterated signed-Gauss loop state: `state 0 s = s`,
    `state (i + 1) s = swap (reduceSigned (state i s))`. -/
def state : Nat → Pair → Pair
  | 0, s => s
  | i + 1, s => swap (reduceSigned (state i s))

private theorem state_det_ne (i : Nat) (s : Pair) (hd : det s ≠ 0) : det (state i s) ≠ 0 := by
  induction i with
  | zero => exact hd
  | succ i ih =>
    simp only [state, det_swap, reduceSigned_det]
    omega

private theorem state_shift (i : Nat) (s : Pair) :
    state i (swap (reduceSigned s)) = state (i + 1) s := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [state, ih]

/-- If `k + 1 < iters fuel s`, then `state k s` did not terminate (it swapped). -/
private theorem iters_swapped (fuel k : Nat) (s : Pair)
    (h : k + 1 < iters fuel s) :
    norm (reduceSigned (state k s)).v < norm (state k s).u := by
  induction k generalizing fuel s with
  | zero =>
    cases fuel with
    | zero => simp [iters] at h
    | succ fuel =>
      simp only [iters] at h
      split at h
      · omega
      · rename_i hlt; simp only [state]; omega
  | succ k ih =>
    cases fuel with
    | zero => simp [iters] at h
    | succ fuel =>
      simp only [iters] at h
      split at h
      · omega
      · rw [← state_shift]
        exact ih fuel (swap (reduceSigned s)) (by omega)

/-- Structural relations between `state i s` and `state (i + 1) s`:
    `norm (state (i+1)).u = norm (reduceSigned (state i)).v`,
    `norm (state (i+1)).v = norm (state i).u`, and
    `2 * |dot (state (i+1)).u (state (i+1)).v| ≤ norm (state i).u`. -/
private theorem step_rel (i : Nat) (s : Pair) (hd : det s ≠ 0) :
    norm (state (i + 1) s).u = norm (reduceSigned (state i s)).v ∧
    norm (state (i + 1) s).v = norm (state i s).u ∧
    2 * |dot (state (i + 1) s).u (state (i + 1) s).v| ≤ norm (state i s).u := by
  refine ⟨rfl, rfl, ?_⟩
  change 2 * |dot (swap (reduceSigned (state i s))).u (swap (reduceSigned (state i s))).v| ≤ _
  rw [dot_swap]
  exact centered_abs (state i s) (state_det_ne i s hd)

private theorem quotient_lower (t : Pair) (hd : det t ≠ 0) :
    (2 * |squot t.u t.v| - 1) * norm t.u ≤ 2 * |dot t.u t.v| := by
  have pos := norm_pos t hd
  have habs := squot_abs t hd
  have hle : |squot t.u t.v| * norm t.u ≤ |dot t.u t.v| + norm t.u / 2 := by
    rw [habs]; exact Int.ediv_mul_le _ (ne_of_gt pos)
  have hdiv : 2 * (norm t.u / 2) ≤ norm t.u := by omega
  nlinarith

/-- Whenever both `state i s` and `state (i + 1) s` swap, `|squot| ≥ 2` at `state (i + 1) s`. -/
private theorem step_q_ge_two (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (h0 : norm (reduceSigned (state i s)).v < norm (state i s).u)
    (h1 : norm (reduceSigned (state (i + 1) s)).v < norm (state (i + 1) s).u) :
    2 ≤ |squot (state (i + 1) s).u (state (i + 1) s).v| := by
  have nz1 := state_det_ne (i + 1) s hd
  have rel := step_rel i s hd
  have rn := reduceSigned_norm_abs (state (i + 1) s) nz1
  rw [rel.2.1] at rn
  have hq0 : 0 ≤ |squot (state (i + 1) s).u (state (i + 1) s).v| := abs_nonneg _
  by_contra hlt
  have hcases : |squot (state (i + 1) s).u (state (i + 1) s).v| = 0 ∨
      |squot (state (i + 1) s).u (state (i + 1) s).v| = 1 := by omega
  rcases hcases with hqzero | hqone
  · rw [hqzero] at rn
    have hlt0 : norm (state (i + 1) s).u < norm (state i s).u := by rw [rel.1]; exact h0
    omega
  · rw [hqone] at rn
    nlinarith [rel.2.2]

/-- For `|q| ≥ 3`: `6 * N_{i+1} + N_{i+2} ≤ N_i`. -/
private theorem step_bound_q_ge_three (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (hq : 3 ≤ |squot (state (i + 1) s).u (state (i + 1) s).v|) :
    6 * norm (state (i + 1) s).u + norm (state (i + 2) s).u ≤ norm (state i s).u := by
  have nz1 := state_det_ne (i + 1) s hd
  have rel0 := step_rel i s hd
  have rel1 := step_rel (i + 1) s hd
  have rn := reduceSigned_norm_abs (state (i + 1) s) nz1
  rw [rel0.2.1, ← rel1.1] at rn
  have ql := quotient_lower (state (i + 1) s) nz1
  have pos1 := norm_pos (state (i + 1) s) nz1
  set q := |squot (state (i + 1) s).u (state (i + 1) s).v|
  have hqmul : q * ((2 * q - 1) * norm (state (i + 1) s).u) ≤
      q * (2 * |dot (state (i + 1) s).u (state (i + 1) s).v|) :=
    mul_le_mul_of_nonneg_left ql (by omega)
  have hq6 : 6 ≤ q * q - q := by nlinarith
  have hq6n : 6 * norm (state (i + 1) s).u ≤ (q * q - q) * norm (state (i + 1) s).u :=
    mul_le_mul_of_nonneg_right hq6 pos1.le
  nlinarith

/-- For `|q| = 2` on a general swapping step (even when `state (i+2)` may terminate):
    `4 * N_{i+1} - N_{i+2} ≤ N_i`. -/
private theorem step_bound_q_eq_two_base (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (hq : |squot (state (i + 1) s).u (state (i + 1) s).v| = 2) :
    4 * norm (state (i + 1) s).u - norm (state (i + 2) s).u ≤ norm (state i s).u := by
  have nz1 := state_det_ne (i + 1) s hd
  have rel0 := step_rel i s hd
  have rel1 := step_rel (i + 1) s hd
  have rn := reduceSigned_norm_abs (state (i + 1) s) nz1
  rw [hq, rel0.2.1, ← rel1.1] at rn
  linarith [rel0.2.2]

private theorem reduced_dot_abs (t : Pair) (hd : det t ≠ 0) :
    |dot (reduceSigned t).u (reduceSigned t).v| =
      abs (|dot t.u t.v| - |squot t.u t.v| * norm t.u) := by
  have pos := norm_pos t hd
  rw [reduceSigned_dot]
  unfold squot
  dsimp only
  split
  · rename_i hge
    have hq : 0 ≤ (dot t.u t.v + norm t.u / 2) / norm t.u :=
      Int.ediv_nonneg (by omega) pos.le
    rw [abs_of_nonneg hq, abs_of_nonneg hge]
  · rename_i hlt
    have hq : 0 ≤ (-dot t.u t.v + norm t.u / 2) / norm t.u :=
      Int.ediv_nonneg (by omega) pos.le
    have hneg : dot t.u t.v < 0 := by omega
    rw [abs_neg, abs_of_nonneg hq, abs_of_neg hneg]
    rw [← abs_neg (dot t.u t.v - -((-dot t.u t.v + norm t.u / 2) / norm t.u) * norm t.u)]
    congr 1
    ring

/-- For `|q_1| = 2` when `state (i+2)` ALSO swaps (so `2 * |d_{i+2}| ≥ 3 * N_{i+2} > N_{i+2}`):
    `N_i = 4 * N_{i+1} + N_{i+2} + 4 * |d_{i+2}|`. -/
private theorem step_identity_q_eq_two (i : Nat) (s : Pair) (hd : det s ≠ 0)
    (h1 : norm (reduceSigned (state (i + 1) s)).v < norm (state (i + 1) s).u)
    (h2 : norm (reduceSigned (state (i + 2) s)).v < norm (state (i + 2) s).u)
    (hq : |squot (state (i + 1) s).u (state (i + 1) s).v| = 2) :
    norm (state i s).u =
      4 * norm (state (i + 1) s).u + norm (state (i + 2) s).u +
        4 * |dot (state (i + 2) s).u (state (i + 2) s).v| := by
  have nz1 := state_det_ne (i + 1) s hd
  have nz2 := state_det_ne (i + 2) s hd
  have rel0 := step_rel i s hd
  have rel1 := step_rel (i + 1) s hd
  have rn := reduceSigned_norm_abs (state (i + 1) s) nz1
  rw [hq, rel0.2.1, ← rel1.1] at rn
  have d2eq : |dot (state (i + 2) s).u (state (i + 2) s).v| =
      abs (|dot (state (i + 1) s).u (state (i + 1) s).v| - 2 * norm (state (i + 1) s).u) := by
    change |dot (swap (reduceSigned (state (i + 1) s))).u
      (swap (reduceSigned (state (i + 1) s))).v| = _
    rw [dot_swap, reduced_dot_abs (state (i + 1) s) nz1, hq]
  have hq2 := step_q_ge_two (i + 1) s hd h1 h2
  have ql2 := quotient_lower (state (i + 2) s) nz2
  have pos2 := norm_pos (state (i + 2) s) nz2
  have h2not : norm (state (i + 2) s).u < 2 * |dot (state (i + 2) s).u (state (i + 2) s).v| := by
    nlinarith
  have hpos : 0 ≤ |dot (state (i + 1) s).u (state (i + 1) s).v| - 2 * norm (state (i + 1) s).u := by
    by_contra hneg
    have habs : |dot (state (i + 2) s).u (state (i + 2) s).v| =
        2 * norm (state (i + 1) s).u - |dot (state (i + 1) s).u (state (i + 1) s).v| := by
      rw [d2eq, abs_of_neg (by omega)]; ring
    nlinarith [rel0.2.2]
  have habs : |dot (state (i + 2) s).u (state (i + 2) s).v| =
      |dot (state (i + 1) s).u (state (i + 1) s).v| - 2 * norm (state (i + 1) s).u := by
    rw [d2eq, abs_of_nonneg hpos]
  nlinarith

/-- Relaxed Pell lower-bound sequence for arbitrary swapping chains (even when the final state
    terminates): `pellN 0 = 1, pellN 1 = 2, pellN 2 = 7`,
    `pellN (k + 3) = 5 * pellN (k + 2) + 5 * pellN (k + 1) - pellN k`. -/
def pellN : Nat → Int
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | k + 3 => 5 * pellN (k + 2) + 5 * pellN (k + 1) - pellN k

def pellY : Nat → Int
  | 0 => 5
  | k + 1 => 5 * pellN (k + 1) - pellN k

private theorem pellN_step (k : Nat) :
    pellN (k + 3) = 5 * pellN (k + 2) + pellY (k + 1) := by
  simp [pellN, pellY]; ring

private theorem pellY_step (k : Nat) :
    pellY (k + 3) = 24 * pellN (k + 2) + 5 * pellY (k + 1) := by
  simp [pellY, pellN]; ring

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

private theorem pell_ratio5 (k : Nat) : 5 * pellN (k + 2) ≤ pellN (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hm := pell_mono (k + 1)
    have hrec : pellN (k + 4) = 5 * pellN (k + 3) + 5 * pellN (k + 2) - pellN (k + 1) := rfl
    change 5 * pellN (k + 3) ≤ pellN (k + 4)
    have hm1 : 0 < pellN (k + 1) := hm.1
    have hm2 : pellN (k + 1) ≤ pellN (k + 2) := hm.2
    omega

private theorem pell_ratio6 (k : Nat) : pellN (k + 4) ≤ 6 * pellN (k + 3) := by
  have h5 := pell_ratio5 k
  have hpos := (pell_mono (k + 1)).1
  have hrec : pellN (k + 4) = 5 * pellN (k + 3) + 5 * pellN (k + 2) - pellN (k + 1) := rfl
  omega

private theorem pell_branch1_le (k : Nat) :
    pellN (k + 3) ≤ 6 * pellN (k + 2) + pellN (k + 1) ∧
    pellY (k + 3) ≤ 29 * pellN (k + 2) + 5 * pellN (k + 1) := by
  cases k with
  | zero => decide
  | succ k =>
    have h6 := pell_ratio6 k
    have hpos := (pell_mono (k + 2)).1
    change pellN (k + 4) ≤ 6 * pellN (k + 3) + pellN (k + 2) ∧
      pellY (k + 4) ≤ 29 * pellN (k + 3) + 5 * pellN (k + 2)
    have hy : pellY (k + 4) = 5 * pellN (k + 4) - pellN (k + 3) := rfl
    rw [hy]
    constructor <;> omega

private theorem pell_branch3_le (k : Nat) :
    pellN (k + 3) ≤ 35 * pellN (k + 1) + 4 * pellN k ∧
    pellY (k + 3) ≤ 169 * pellN (k + 1) + 19 * pellN k := by
  match k with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    have h6a : pellN (m + 4) ≤ 6 * pellN (m + 3) := pell_ratio6 m
    have h6b : pellN (m + 5) ≤ 6 * pellN (m + 4) := pell_ratio6 (m + 1)
    have h5 : 5 * pellN (m + 2) ≤ pellN (m + 3) := pell_ratio5 m
    have hpos1 : 0 < pellN (m + 2) := (pell_mono (m + 2)).1
    have hpos2 : 0 < pellN (m + 3) := (pell_mono (m + 3)).1
    have hrec : pellN (m + 5) = 5 * pellN (m + 4) + 5 * pellN (m + 3) - pellN (m + 2) := rfl
    change pellN (m + 5) ≤ 35 * pellN (m + 3) + 4 * pellN (m + 2) ∧
      pellY (m + 5) ≤ 169 * pellN (m + 3) + 19 * pellN (m + 2)
    have hy : pellY (m + 5) = 5 * pellN (m + 5) - pellN (m + 4) := rfl
    rw [hy, hrec]
    omega

/-- Uniform Pell lower bound on any chain of `k` consecutive swapping iterations:
    if `state i s, ..., state (i + k - 1) s` all swap, then `pellN k ≤ norm (state i s).u`
    and (for `k ≥ 1`) `pellY k ≤ 5 * norm (state i s).u - norm (state (i + 1) s).u`. -/
private theorem pell_lower_bound (k : Nat) :
    ∀ i s, det s ≠ 0 →
      (∀ j < k, norm (reduceSigned (state (i + j) s)).v < norm (state (i + j) s).u) →
      pellN k ≤ norm (state i s).u ∧
      (k = 0 ∨ pellY k ≤ 5 * norm (state i s).u - norm (state (i + 1) s).u) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i s hd hsw
    match k with
    | 0 =>
      have pos := norm_pos (state i s) (state_det_ne i s hd)
      exact ⟨by simp [pellN]; omega, Or.inl rfl⟩
    | 1 =>
      have h0 : norm (reduceSigned (state i s)).v < norm (state i s).u := by
        simpa using hsw 0 (by omega)
      have rel := step_rel i s hd
      have pos1 := norm_pos (state (i + 1) s) (state_det_ne (i + 1) s hd)
      have hlt : norm (state (i + 1) s).u < norm (state i s).u := by rw [rel.1]; exact h0
      exact ⟨by simp [pellN]; omega, Or.inr (by simp [pellY, pellN]; omega)⟩
    | 2 =>
      have h0 : norm (reduceSigned (state i s)).v < norm (state i s).u := by
        simpa using hsw 0 (by omega)
      have h1 : norm (reduceSigned (state (i + 1) s)).v < norm (state (i + 1) s).u :=
        hsw 1 (by omega)
      have rel1 := step_rel (i + 1) s hd
      have pos2 := norm_pos (state (i + 2) s) (state_det_ne (i + 2) s hd)
      have hlt2 : norm (state (i + 2) s).u < norm (state (i + 1) s).u := by rw [rel1.1]; exact h1
      have hq2 := step_q_ge_two i s hd h0 h1
      by_cases hq3 : 3 ≤ |squot (state (i + 1) s).u (state (i + 1) s).v|
      · have hb := step_bound_q_ge_three i s hd hq3
        exact ⟨by simp [pellN]; omega, Or.inr (by simp [pellY, pellN]; omega)⟩
      · have hqeq : |squot (state (i + 1) s).u (state (i + 1) s).v| = 2 := by omega
        have hb := step_bound_q_eq_two_base i s hd hqeq
        exact ⟨by simp [pellN]; omega, Or.inr (by simp [pellY, pellN]; omega)⟩
    | m + 3 =>
      have h0 : norm (reduceSigned (state i s)).v < norm (state i s).u := by
        simpa using hsw 0 (by omega)
      have h1 : norm (reduceSigned (state (i + 1) s)).v < norm (state (i + 1) s).u :=
        hsw 1 (by omega)
      have h2 : norm (reduceSigned (state (i + 2) s)).v < norm (state (i + 2) s).u :=
        hsw 2 (by omega)
      have ih1 := ih (m + 2) (by omega) (i + 1) s hd (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsw (j + 1) (by omega))
      have ih2 := ih (m + 1) (by omega) (i + 2) s hd (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 2 j] using hsw (j + 2) (by omega))
      have ih3 := ih m (by omega) (i + 3) s hd (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 3 j] using hsw (j + 3) (by omega))
      have hN1 : pellN (m + 2) ≤ norm (state (i + 1) s).u := ih1.1
      have hN2 : pellN (m + 1) ≤ norm (state (i + 2) s).u := ih2.1
      have hN3 : pellN m ≤ norm (state (i + 3) s).u := ih3.1
      have hY2 : pellY (m + 1) ≤ 5 * norm (state (i + 2) s).u - norm (state (i + 3) s).u := by
        rcases ih2.2 with h | h
        · omega
        · exact h
      have hq1_ge2 := step_q_ge_two i s hd h0 h1
      by_cases hq1_ge3 : 3 ≤ |squot (state (i + 1) s).u (state (i + 1) s).v|
      · have hb := step_bound_q_ge_three i s hd hq1_ge3
        have hbr := pell_branch1_le m
        exact ⟨by omega, Or.inr (by omega)⟩
      · have hq1_eq2 : |squot (state (i + 1) s).u (state (i + 1) s).v| = 2 := by omega
        have hid1 := step_identity_q_eq_two i s hd h1 h2 hq1_eq2
        have hq2_ge2 : 2 ≤ |squot (state (i + 2) s).u (state (i + 2) s).v| :=
          step_q_ge_two (i + 1) s hd h1 h2
        by_cases hq2_ge3 : 3 ≤ |squot (state (i + 2) s).u (state (i + 2) s).v|
        · have hb2 := step_bound_q_ge_three (i + 1) s hd hq2_ge3
          have nz2 := state_det_ne (i + 2) s hd
          have ql2 := quotient_lower (state (i + 2) s) nz2
          have pos2 := norm_pos (state (i + 2) s) nz2
          have hd2 : 5 * norm (state (i + 2) s).u ≤
              2 * |dot (state (i + 2) s).u (state (i + 2) s).v| := by
            have h5 : 5 ≤ 2 * |squot (state (i + 2) s).u (state (i + 2) s).v| - 1 := by omega
            have h5n : 5 * norm (state (i + 2) s).u ≤
                (2 * |squot (state (i + 2) s).u (state (i + 2) s).v| - 1) *
                  norm (state (i + 2) s).u :=
              mul_le_mul_of_nonneg_right h5 pos2.le
            omega
          have hbr := pell_branch3_le m
          have hN0_ge : 4 * norm (state (i + 1) s).u + 11 * norm (state (i + 2) s).u ≤
              norm (state i s).u := by omega
          have hN1_ge : 6 * norm (state (i + 2) s).u + norm (state (i + 3) s).u ≤
              norm (state (i + 1) s).u := by simpa [Nat.add_assoc] using hb2
          exact ⟨by omega, Or.inr (by omega)⟩
        · have hq2_eq2 : |squot (state (i + 2) s).u (state (i + 2) s).v| = 2 := by omega
          have nz2 := state_det_ne (i + 2) s hd
          have rel1 := step_rel (i + 1) s hd
          have rel2 := step_rel (i + 2) s hd
          have rn2 := reduceSigned_norm_abs (state (i + 2) s) nz2
          rw [hq2_eq2, rel1.2.1, ← rel2.1] at rn2
          have hN0 : norm (state i s).u =
              5 * norm (state (i + 1) s).u +
                (5 * norm (state (i + 2) s).u - norm (state (i + 3) s).u) := by
            nlinarith
          have hps := pellN_step m
          have hys := pellY_step m
          exact ⟨by omega, Or.inr (by omega)⟩

/-- Sharp 15-iteration bound for no-sort signed Gauss reduction:
    if `norm s.u < 2^35`, then `iters fuel s ≤ 15` directly from `pellN 15 = 66840723224 > 2^35`. -/
theorem iters_bounded_sharp (fuel : Nat) (s : Pair) (nonzero : det s ≠ 0)
    (hnu : norm s.u < 2 ^ 35) : iters fuel s ≤ 15 := by
  by_contra hgt
  have hsw : ∀ j < 15, norm (reduceSigned (state (0 + j) s)).v < norm (state (0 + j) s).u :=
    fun j hj => by
      simp only [Nat.zero_add]
      exact iters_swapped fuel j s (by omega)
  have hb := pell_lower_bound 15 0 s nonzero hsw
  have hval : pellN 15 = 66840723224 := by decide
  have hN0 : 66840723224 ≤ norm s.u := by
    rw [← hval]
    exact hb.1
  omega

end Iterations
end HermiteSVP.Gauss
