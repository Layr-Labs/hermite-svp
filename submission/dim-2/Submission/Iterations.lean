import Submission.Gauss

namespace HermiteSVP.Gauss37

structure GState where
  u : Vec2
  v : Vec2

def GState.q (s : GState) : Int := roundAway (s.u.dot s.v) s.u.norm
def GState.v' (s : GState) : Vec2 := s.v.subMul s.q s.u
def GState.done (s : GState) : Bool := decide (s.u.norm ≤ s.v'.norm)
def GState.step (s : GState) : GState := ⟨s.v', s.u⟩

def GState.iter : Nat → GState → GState
  | 0, s => s
  | n + 1, s => GState.iter n s.step

theorem GState.iter_succ (n : Nat) (s : GState) :
    GState.iter (n + 1) s = (GState.iter n s).step := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih s.step

theorem GState.det_iter (n : Nat) (s : GState) :
    |(GState.iter n s).u.det (GState.iter n s).v| = |s.u.det s.v| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GState.iter_succ]
    change |(GState.iter n s).v'.det (GState.iter n s).u| = _
    rw [Vec2.det_swap, abs_neg, GState.v', Vec2.det_subMul]
    exact ih

theorem GState.det_ne_zero_iter {n : Nat} {s : GState} (hdet : s.u.det s.v ≠ 0) :
    (GState.iter n s).u.det (GState.iter n s).v ≠ 0 := by
  intro h0
  have := GState.det_iter n s
  rw [h0, abs_zero] at this
  exact hdet (abs_eq_zero.mp this.symm)

theorem GState.norms_lt_iter {n : Nat} {s : GState} {M : Int}
    (hdet : s.u.det s.v ≠ 0) (hu : s.u.norm < M) (hv : s.v.norm < M) :
    (GState.iter n s).u.norm < M ∧ (GState.iter n s).v.norm < M := by
  induction n with
  | zero => exact ⟨hu, hv⟩
  | succ n ih =>
    rw [GState.iter_succ]
    have hun := (Vec2.norm_pos_of_det_ne_zero (GState.det_ne_zero_iter (n := n) hdet)).1
    have hv' : (GState.iter n s).v'.norm ≤ (GState.iter n s).v.norm := roundAway_norm_le hun
    exact ⟨lt_of_le_of_lt hv' ih.2, ih.1⟩

theorem GState.inLattice_iter {basis : Basis 2} (n : Nat) (s : GState)
    (hu : InLattice basis s.u.toVector) (hv : InLattice basis s.v.toVector) :
    InLattice basis (GState.iter n s).u.toVector ∧ InLattice basis (GState.iter n s).v.toVector := by
  induction n with
  | zero => exact ⟨hu, hv⟩
  | succ n ih =>
    rw [GState.iter_succ]
    exact ⟨inLattice_subMul _ ih.1 ih.2, ih.1⟩

/-! ## Sharp 15-round Pell lower bound -/

/-- Exact two-component Pell lower-bound sequence `(A_k, B_k)` proving
`A_k ≤ N (14 - k)` and `B_k ≤ 5 * N (14 - k) - N (15 - k)` whenever 15 consecutive
rounds fail to terminate. At `k = 14`, `A_14 = 82595232774 > 2^35`, contradicting
the input column norm bound `N 0 < 2^35`. -/
def pellPair : Nat → Int × Int
  | 0 => (2, 9)
  | 1 => (9, 43)
  | k + 2 =>
    let a1 := (pellPair (k + 1)).1
    let b0 := (pellPair k).2
    (5 * a1 + b0, 24 * a1 + 5 * b0)

def pellA (k : Nat) : Int := (pellPair k).1
def pellB (k : Nat) : Int := (pellPair k).2

theorem pell_step_ineqs (k : Nat) (hk : k ≤ 12) :
    let a0 := pellA k; let b0 := pellB k
    let a1 := pellA (k + 1)
    let a2 := pellA (k + 2); let b2 := pellB (k + 2)
    a2 ≤ 6 * a1 + a0 ∧
    b2 ≤ 29 * a1 + 5 * a0 ∧
    a2 ≤ 4 * a1 + 11 * a0 ∧
    b2 ≤ 19 * a1 + 55 * a0 := by
  interval_cases k <;> decide

theorem pellA_14 : pellA 14 = 82595232774 := by decide

private theorem step_u (s : GState) (i : Nat) :
    (GState.iter (i + 1) s).v = (GState.iter i s).u := by
  rw [GState.iter_succ]; rfl

private theorem step_u_next (s : GState) (i : Nat) :
    (GState.iter (i + 1) s).u = (GState.iter i s).v' := by
  rw [GState.iter_succ]; rfl

/-- Notation for the sequence of `u` norms and inner products along an execution. -/
private def N (s : GState) (i : Nat) : Int := (GState.iter i s).u.norm
private def D (s : GState) (i : Nat) : Int := (GState.iter i s).u.dot (GState.iter i s).v
private def Q (s : GState) (i : Nat) : Int := (GState.iter i s).q

private theorem N_pos {s : GState} (hdet : s.u.det s.v ≠ 0) (i : Nat) : 0 < N s i :=
  (Vec2.norm_pos_of_det_ne_zero (GState.det_ne_zero_iter (n := i) hdet)).1

private theorem N_gt_next {s : GState} {i : Nat} (hnd : (GState.iter i s).done = false) :
    N s (i + 1) < N s i := by
  unfold N
  rw [step_u_next]
  unfold GState.done at hnd
  simp only [decide_eq_false_iff_not, not_le] at hnd
  exact hnd

private theorem dot_next_eq (s : GState) (i : Nat) :
    D s (i + 1) = D s i - Q s i * N s i := by
  unfold D Q N
  rw [GState.iter_succ]
  change (GState.iter i s).v'.dot (GState.iter i s).u = _
  rw [Vec2.dot_comm, GState.v', Vec2.dot_subMul]

private theorem dot_bound_of_succ {s : GState} (hdet : s.u.det s.v ≠ 0) (i : Nat) :
    |2 * D s (i + 1)| ≤ N s i := by
  rw [dot_next_eq]
  exact roundAway_rem_bound (N_pos hdet i)

private theorem norm_identity (s : GState) (i : Nat) :
    N s i = N s (i + 2) + Q s (i + 1) ^ 2 * N s (i + 1) + 2 * Q s (i + 1) * D s (i + 2) := by
  have h1 : N s (i + 2) = N s i - 2 * Q s (i + 1) * D s (i + 1) + Q s (i + 1) ^ 2 * N s (i + 1) := by
    unfold N D Q
    rw [step_u_next]
    change (GState.iter (i + 1) s).v'.norm = _
    rw [GState.v', Vec2.norm_subMul, step_u]
  have h2 : D s (i + 2) = D s (i + 1) - Q s (i + 1) * N s (i + 1) := dot_next_eq s (i + 1)
  rw [h1, h2]; ring

private theorem abs_Q_ge_two {s : GState} {i : Nat} (hdet : s.u.det s.v ≠ 0)
    (hnd0 : (GState.iter i s).done = false) (hnd1 : (GState.iter (i + 1) s).done = false) :
    2 ≤ |Q s (i + 1)| := by
  have hdot := dot_bound_of_succ hdet i
  have hlt0 := N_gt_next hnd0
  have hlt1 := N_gt_next hnd1
  have hnorm : N s (i + 2) = N s i - 2 * Q s (i + 1) * D s (i + 1) + Q s (i + 1) ^ 2 * N s (i + 1) := by
    unfold N D Q
    rw [step_u_next]
    change (GState.iter (i + 1) s).v'.norm = _
    rw [GState.v', Vec2.norm_subMul, step_u]
  by_contra hlt2
  have hq : Q s (i + 1) = -1 ∨ Q s (i + 1) = 0 ∨ Q s (i + 1) = 1 := by
    rw [not_le, abs_lt] at hlt2; omega
  rw [abs_le] at hdot
  rcases hq with h | h | h <;> rw [h] at hnorm <;> nlinarith

/-- Sign-aligned remainder `δ_i = sign(Q_{i+1}) * D_{i+2}` satisfies `2 * δ_i ≥ -N_{i+2}` when `|Q_{i+1}| = 2`. -/
private theorem q2_rem_lower {s : GState} {i : Nat} (hdet : s.u.det s.v ≠ 0)
    (hq2 : |Q s (i + 1)| = 2) :
    -N s (i + 2) ≤ Q s (i + 1) * D s (i + 2) := by
  have hdot := dot_bound_of_succ hdet i
  have hnext := dot_next_eq s (i + 1)
  have hid := norm_identity s i
  have hq_cases : Q s (i + 1) = 2 ∨ Q s (i + 1) = -2 := by
    exact abs_eq (by decide : (0 : Int) ≤ 2) |>.mp hq2
  rw [abs_le] at hdot
  rcases hq_cases with hq | hq <;> rw [hq] at hnext hid ⊢ <;> nlinarith

/-- When `|Q_{i+1}| ≥ 3`, `N_i ≥ 6 * N_{i+1} + N_{i+2}`. -/
private theorem step_ge3 {s : GState} {i : Nat} (hdet : s.u.det s.v ≠ 0)
    (hq3 : 3 ≤ |Q s (i + 1)|) :
    6 * N s (i + 1) + N s (i + 2) ≤ N s i := by
  have hid := norm_identity s i
  have hdot := dot_bound_of_succ hdet (i + 1)
  have hN1 := N_pos hdet (i + 1)
  have hq_sq : Q s (i + 1) ^ 2 = |Q s (i + 1)| ^ 2 := (sq_abs _).symm
  have hprod : -(|Q s (i + 1)| * N s (i + 1)) ≤ 2 * Q s (i + 1) * D s (i + 2) := by
    have habs : |2 * Q s (i + 1) * D s (i + 2)| ≤ |Q s (i + 1)| * N s (i + 1) := by
      have : |2 * Q s (i + 1) * D s (i + 2)| = |Q s (i + 1)| * |2 * D s (i + 2)| := by
        rw [show 2 * Q s (i + 1) * D s (i + 2) = Q s (i + 1) * (2 * D s (i + 2)) by ring, abs_mul]
      rw [this]
      exact mul_le_mul_of_nonneg_left hdot (abs_nonneg _)
    exact (abs_le.mp habs).1
  have hq_quad : 6 ≤ |Q s (i + 1)| ^ 2 - |Q s (i + 1)| := by nlinarith
  have hmul : 6 * N s (i + 1) ≤ (|Q s (i + 1)| ^ 2 - |Q s (i + 1)|) * N s (i + 1) :=
    mul_le_mul_of_nonneg_right hq_quad (by omega)
  nlinarith

/-- When `|Q_{i+1}| = 2` and `|Q_{i+2}| ≥ 2`, `Q_{i+1}` and `D_{i+2}` have the same sign,
so `Q_{i+1} * D_{i+2} = 2 * |D_{i+2}|`. -/
private theorem q2_same_sign {s : GState} {i : Nat} (hdet : s.u.det s.v ≠ 0)
    (hq2 : |Q s (i + 1)| = 2) (hqnext : 2 ≤ |Q s (i + 2)|) :
    Q s (i + 1) * D s (i + 2) = 2 * |D s (i + 2)| := by
  have hlow := q2_rem_lower hdet hq2
  have h3 : 3 * N s (i + 2) ≤ 2 * |D s (i + 2)| :=
    (roundAway_abs_ge_two_iff (N_pos hdet (i + 2))).mp hqnext
  have hN2 := N_pos hdet (i + 2)
  have hq_cases : Q s (i + 1) = 2 ∨ Q s (i + 1) = -2 :=
    (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq2
  rcases hq_cases with hq | hq
  · rw [hq] at hlow ⊢
    have hD : 0 ≤ D s (i + 2) := by
      by_contra hneg
      have habs : |D s (i + 2)| = -D s (i + 2) := abs_of_neg (by omega)
      rw [habs] at h3; omega
    rw [abs_of_nonneg hD]
  · rw [hq] at hlow ⊢
    have hD : D s (i + 2) ≤ 0 := by
      by_contra hpos
      have habs : |D s (i + 2)| = D s (i + 2) := abs_of_pos (by omega)
      rw [habs] at h3; omega
    rw [abs_of_nonpos hD]; ring

/-- When `|Q_{i+1}| = 2` and `|Q_{i+2}| = 2`, we have the exact linear identity
`N_i = 5 * N_{i+1} + 5 * N_{i+2} - N_{i+3}`. -/
private theorem step_q2_q2 {s : GState} {i : Nat} (hdet : s.u.det s.v ≠ 0)
    (hq1 : |Q s (i + 1)| = 2) (hq2 : |Q s (i + 2)| = 2) :
    N s i = 5 * N s (i + 1) + 5 * N s (i + 2) - N s (i + 3) := by
  have hid1 := norm_identity s i
  have hid2 := norm_identity s (i + 1)
  have hnext2 := dot_next_eq s (i + 2)
  have hsame := q2_same_sign hdet hq1 (by omega)
  have hq1_sq : Q s (i + 1) ^ 2 = 4 := by rw [← sq_abs, hq1]; norm_num
  have hq2_sq : Q s (i + 2) ^ 2 = 4 := by rw [← sq_abs, hq2]; norm_num
  have hq2_cases : Q s (i + 2) = 2 ∨ Q s (i + 2) = -2 :=
    (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq2
  have hD2_abs : 2 * |D s (i + 2)| = Q s (i + 2) * D s (i + 2) := by
    have h3 := (roundAway_abs_ge_two_iff (N_pos hdet (i + 2))).mp (by omega : 2 ≤ |Q s (i + 2)|)
    have hN2 := N_pos hdet (i + 2)
    have hrem := dot_bound_of_succ hdet (i + 2)
    rw [abs_le] at hrem
    rcases hq2_cases with h | h <;> rw [h] at hnext2 ⊢
    · have hpos : 0 ≤ D s (i + 2) := by nlinarith
      rw [abs_of_nonneg hpos]
    · have hneg : D s (i + 2) ≤ 0 := by nlinarith
      rw [abs_of_nonpos hneg]; ring
  rw [hq1_sq] at hid1
  rw [hq2_sq] at hid2
  -- Now hid1 has 2 * Q_{i+1} * D_{i+2} = 4 * |D_{i+2}| = 2 * Q_{i+2} * D_{i+2}
  -- and D_{i+2} = Q_{i+2} * N_{i+2} + D_{i+3}, so
  -- 2 * Q_{i+2} * D_{i+2} = 2 * Q_{i+2}^2 * N_{i+2} + 2 * Q_{i+2} * D_{i+3}
  -- = 8 * N_{i+2} + (N_{i+1} - N_{i+3} - 4 * N_{i+2}) = N_{i+1} + 4 * N_{i+2} - N_{i+3}!
  have hsub : 2 * Q s (i + 1) * D s (i + 2) = N s (i + 1) + 4 * N s (i + 2) - N s (i + 3) := by
    have h1 : 2 * Q s (i + 1) * D s (i + 2) = 2 * (Q s (i + 1) * D s (i + 2)) := by ring
    rw [h1, hsame, hD2_abs]
    have h2 : D s (i + 2) = Q s (i + 2) * N s (i + 2) + D s (i + 3) := by linarith
    have h3 : 2 * (Q s (i + 2) * D s (i + 2)) =
        2 * Q s (i + 2) ^ 2 * N s (i + 2) + 2 * Q s (i + 2) * D s (i + 3) := by
      rw [h2]; ring
    rw [h3, hq2_sq]; linarith
  linarith

/-- When `|Q_{i+1}| = 2` and `|Q_{i+2}| ≥ 3`, `N_i ≥ 4 * N_{i+1} + 11 * N_{i+2}`. -/
private theorem step_q2_ge3 {s : GState} {i : Nat} (hdet : s.u.det s.v ≠ 0)
    (hq1 : |Q s (i + 1)| = 2) (hq2 : 3 ≤ |Q s (i + 2)|) :
    4 * N s (i + 1) + 11 * N s (i + 2) ≤ N s i := by
  have hid1 := norm_identity s i
  have hsame := q2_same_sign hdet hq1 (by omega)
  have hq1_sq : Q s (i + 1) ^ 2 = 4 := by rw [← sq_abs, hq1]; norm_num
  have h5 : 5 * N s (i + 2) ≤ 2 * |D s (i + 2)| :=
    (roundAway_abs_ge_three_iff (N_pos hdet (i + 2))).mp hq2
  rw [hq1_sq] at hid1
  have : 2 * Q s (i + 1) * D s (i + 2) = 2 * (2 * |D s (i + 2)|) := by
    rw [← hsame]; ring
  linarith

/-- Strong induction proving `(pellA k ≤ N (14 - k) ∧ pellB k ≤ 5 * N (14 - k) - N (15 - k))`
for all `k ≤ 14` whenever rounds `0..14` all fail to terminate. -/
private theorem pell_invariant {s : GState} (hdet : s.u.det s.v ≠ 0)
    (hnd : ∀ j < 15, (GState.iter j s).done = false) :
    ∀ k ≤ 14, pellA k ≤ N s (14 - k) ∧ pellB k ≤ 5 * N s (14 - k) - N s (15 - k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    match k with
    | 0 =>
      have hpos : 1 ≤ N s 15 := N_pos hdet 15
      have hlt : N s 15 < N s 14 := N_gt_next (hnd 14 (by omega))
      change 2 ≤ N s 14 ∧ 9 ≤ 5 * N s 14 - N s 15
      constructor <;> omega
    | 1 =>
      have hpos : 1 ≤ N s 15 := N_pos hdet 15
      have hlt14 : N s 15 < N s 14 := N_gt_next (hnd 14 (by omega))
      have hq14 : 2 ≤ |Q s 14| := abs_Q_ge_two hdet (hnd 13 (by omega)) (hnd 14 (by omega))
      change 9 ≤ N s 13 ∧ 43 ≤ 5 * N s 13 - N s 14
      by_cases hq3 : 3 ≤ |Q s 14|
      · have h : 6 * N s 14 + N s 15 ≤ N s 13 := step_ge3 (i := 13) hdet hq3
        constructor <;> omega
      · have hq2 : |Q s 14| = 2 := by omega
        have hlow : -N s 15 ≤ Q s 14 * D s 15 := q2_rem_lower (i := 13) hdet hq2
        have hid : N s 13 = N s 15 + Q s 14 ^ 2 * N s 14 + 2 * Q s 14 * D s 15 := norm_identity s 13
        have hsq : Q s 14 ^ 2 = 4 := by rw [← sq_abs, hq2]; norm_num
        rw [hsq] at hid
        have heven : ∃ t : Int, Q s 14 * D s 15 = 2 * t := by
          rcases (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq2 with h | h
          · exact ⟨D s 15, by rw [h]⟩
          · exact ⟨-D s 15, by rw [h]; ring⟩
        obtain ⟨t, ht⟩ := heven
        by_cases hN15 : N s 15 = 1
        · have : 0 ≤ t := by omega
          constructor <;> nlinarith
        · have : 2 ≤ N s 15 := by omega
          have hmul : 2 * Q s 14 * D s 15 = 2 * (Q s 14 * D s 15) := by ring
          constructor <;> omega
    | m + 2 =>
      have hm12 : m ≤ 12 := by omega
      have ⟨hA0, hB0⟩ := ih m (by omega) (by omega)
      have ⟨hA1, _⟩ := ih (m + 1) (by omega) (by omega)
      set idx := 12 - m
      have hidx0 : 14 - m = idx + 2 := by omega
      have hidx1 : 14 - (m + 1) = idx + 1 := by omega
      have hidx2 : 14 - (m + 2) = idx := by omega
      have hidx3 : 15 - (m + 2) = idx + 1 := by omega
      have hidx4 : 15 - m = idx + 3 := by omega
      rw [hidx0] at hA0 hB0
      rw [hidx4] at hB0
      rw [hidx1] at hA1
      rw [hidx2, hidx3]
      have ⟨hc1A, hc1B, hc3A, hc3B⟩ := pell_step_ineqs m hm12
      have hq1 : 2 ≤ |Q s (idx + 1)| :=
        abs_Q_ge_two hdet (hnd idx (by omega)) (hnd (idx + 1) (by omega))
      have hq2 : 2 ≤ |Q s (idx + 2)| :=
        abs_Q_ge_two hdet (hnd (idx + 1) (by omega)) (hnd (idx + 2) (by omega))
      by_cases h1ge3 : 3 ≤ |Q s (idx + 1)|
      · have h := step_ge3 (i := idx) hdet h1ge3
        constructor <;> linarith
      · have h1eq2 : |Q s (idx + 1)| = 2 := by omega
        by_cases h2ge3 : 3 ≤ |Q s (idx + 2)|
        · have h := step_q2_ge3 (i := idx) hdet h1eq2 h2ge3
          constructor <;> linarith
        · have h2eq2 : |Q s (idx + 2)| = 2 := by omega
          have h := step_q2_q2 (i := idx) hdet h1eq2 h2eq2
          have hA2 : pellA (m + 2) = 5 * pellA (m + 1) + pellB m := rfl
          have hB2 : pellB (m + 2) = 24 * pellA (m + 1) + 5 * pellB m := rfl
          constructor <;> linarith

/-- Every eligible `dim-2` basis terminates in at most 15 total rounds
(i.e. `r < 15` nonterminal rounds followed by a terminal round at index `r`). -/
theorem terminates_lt_15 {s : GState} (hdet : s.u.det s.v ≠ 0) (hu : s.u.norm < 2 ^ 35) :
    ∃ r < 15, (∀ j < r, (GState.iter j s).done = false) ∧ (GState.iter r s).done = true := by
  by_cases hex : ∃ r < 15, (GState.iter r s).done = true
  · classical
    let r := Nat.find hex
    have hr := Nat.find_spec hex
    refine ⟨r, hr.1, ?_, hr.2⟩
    intro j hj
    have hnot : ¬ (j < 15 ∧ (GState.iter j s).done = true) := Nat.find_min hex hj
    cases hdj : (GState.iter j s).done
    · rfl
    · exact False.elim (hnot ⟨by omega, hdj⟩)
  · exfalso
    have hnd : ∀ j < 15, (GState.iter j s).done = false := by
      intro j hj
      cases hdj : (GState.iter j s).done
      · rfl
      · exact False.elim (hex ⟨j, hj, hdj⟩)
    have ⟨hA14, _⟩ := pell_invariant hdet hnd 14 (le_refl 14)
    rw [pellA_14] at hA14
    change 82595232774 ≤ s.u.norm at hA14
    omega

/-! ## Sharp 14-round Pell lower bound for sorted inputs (`u.norm ≤ v.norm`) -/

def pellZPair : Nat → Int × Int
  | 0 => (2, 9)
  | 1 => (13, 63)
  | k + 2 =>
    let a1 := (pellZPair (k + 1)).1
    let b0 := (pellZPair k).2
    (5 * a1 + b0, 24 * a1 + 5 * b0)

def pellZA (k : Nat) : Int := (pellZPair k).1
def pellZB (k : Nat) : Int := (pellZPair k).2

theorem pellZ_step_ineqs (k : Nat) (hk : k ≤ 11) :
    let a0 := pellZA k
    let a1 := pellZA (k + 1)
    let a2 := pellZA (k + 2); let b2 := pellZB (k + 2)
    a2 ≤ 6 * a1 + a0 ∧
    b2 ≤ 29 * a1 + 5 * a0 ∧
    a2 ≤ 4 * a1 + 11 * a0 ∧
    b2 ≤ 19 * a1 + 55 * a0 := by
  interval_cases k <;> decide

private theorem norm_ne_three (v : Vec2) : v.norm ≠ 3 := by
  intro h
  unfold Vec2.norm at h
  have hx1 : -1 ≤ v.x ∧ v.x ≤ 1 := by constructor <;> nlinarith [sq_nonneg v.y]
  have hy1 : -1 ≤ v.y ∧ v.y ≤ 1 := by constructor <;> nlinarith [sq_nonneg v.x]
  have hx : v.x = -1 ∨ v.x = 0 ∨ v.x = 1 := by omega
  have hy : v.y = -1 ∨ v.y = 0 ∨ v.y = 1 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at h <;> norm_num at h

private theorem sq_ne_two (d : Int) : d ^ 2 ≠ 2 := by
  intro h
  have hd1 : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith
  have hd : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl | rfl <;> norm_num at h

private theorem pellZ_invariant {s : GState} (hdet : s.u.det s.v ≠ 0)
    (hnd : ∀ j < 14, (GState.iter j s).done = false) :
    ∀ k ≤ 13, pellZA k ≤ N s (13 - k) ∧ pellZB k ≤ 5 * N s (13 - k) - N s (14 - k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    match k with
    | 0 =>
      have hpos : 1 ≤ N s 14 := N_pos hdet 14
      have hlt : N s 14 < N s 13 := N_gt_next (hnd 13 (by omega))
      change 2 ≤ N s 13 ∧ 9 ≤ 5 * N s 13 - N s 14
      constructor <;> omega
    | 1 =>
      have hpos : 1 ≤ N s 14 := N_pos hdet 14
      have hlt13 : N s 14 < N s 13 := N_gt_next (hnd 13 (by omega))
      have hq13 : 2 ≤ |Q s 13| := abs_Q_ge_two hdet (hnd 12 (by omega)) (hnd 13 (by omega))
      have hne3_14 : N s 14 ≠ 3 := norm_ne_three _
      have hne3_13 : N s 13 ≠ 3 := norm_ne_three _
      change 13 ≤ N s 12 ∧ 63 ≤ 5 * N s 12 - N s 13
      by_cases hq3 : 3 ≤ |Q s 13|
      · have h : 6 * N s 13 + N s 14 ≤ N s 12 := step_ge3 (i := 12) hdet hq3
        constructor <;> omega
      · have hq2 : |Q s 13| = 2 := by omega
        have hlow : -N s 14 ≤ Q s 13 * D s 14 := q2_rem_lower (i := 12) hdet hq2
        have hid : N s 12 = N s 14 + Q s 13 ^ 2 * N s 13 + 2 * Q s 13 * D s 14 := norm_identity s 12
        have hsq : Q s 13 ^ 2 = 4 := by rw [← sq_abs, hq2]; norm_num
        rw [hsq] at hid
        have h2mul : 2 * Q s 13 * D s 14 = 2 * (Q s 13 * D s 14) := by ring
        have heven : ∃ t : Int, Q s 13 * D s 14 = 2 * t := by
          rcases (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq2 with h | h
          · exact ⟨D s 14, by rw [h]⟩
          · exact ⟨-D s 14, by rw [h]; ring⟩
        obtain ⟨t, ht⟩ := heven
        by_cases hN14_1 : N s 14 = 1
        · by_cases hN13_2 : N s 13 = 2
          · -- N 14 = 1, N 13 = 2 => D 14 ≠ 0 (since det^2 ≠ 2), so |D 14| ≥ 1, and 2*t ≥ -1 => t ≥ 1!
            have hD_ne0 : D s 14 ≠ 0 := by
              intro h0
              have hlag : N s 14 * N s 13 = D s 14 ^ 2 + ((GState.iter 14 s).u.det (GState.iter 14 s).v) ^ 2 := by
                have := Vec2.lagrange (GState.iter 14 s).u (GState.iter 14 s).v
                simpa [N, D, step_u] using this
              rw [hN14_1, hN13_2, h0] at hlag
              exact sq_ne_two _ (by linarith)
            have ht_ne0 : t ≠ 0 := by
              intro ht0
              rw [ht0] at ht
              rcases (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq2 with h | h <;> rw [h] at ht <;> omega
            have ht_ge1 : 1 ≤ t := by omega
            constructor <;> omega
          · have hN13_4 : 4 ≤ N s 13 := by omega
            have ht0 : 0 ≤ t := by omega
            constructor <;> omega
        · by_cases hN14_2 : N s 14 = 2
          · have hN13_4 : 4 ≤ N s 13 := by omega
            constructor <;> omega
          · have hN14_4 : 4 ≤ N s 14 := by omega
            constructor <;> omega
    | m + 2 =>
      have hm11 : m ≤ 11 := by omega
      have ⟨hA0, hB0⟩ := ih m (by omega) (by omega)
      have ⟨hA1, _⟩ := ih (m + 1) (by omega) (by omega)
      set idx := 11 - m
      have hidx0 : 13 - m = idx + 2 := by omega
      have hidx1 : 13 - (m + 1) = idx + 1 := by omega
      have hidx2 : 13 - (m + 2) = idx := by omega
      have hidx3 : 14 - (m + 2) = idx + 1 := by omega
      have hidx4 : 14 - m = idx + 3 := by omega
      rw [hidx0] at hA0 hB0
      rw [hidx4] at hB0
      rw [hidx1] at hA1
      rw [hidx2, hidx3]
      have ⟨hc1A, hc1B, hc3A, hc3B⟩ := pellZ_step_ineqs m hm11
      have hq1 : 2 ≤ |Q s (idx + 1)| :=
        abs_Q_ge_two hdet (hnd idx (by omega)) (hnd (idx + 1) (by omega))
      have hq2 : 2 ≤ |Q s (idx + 2)| :=
        abs_Q_ge_two hdet (hnd (idx + 1) (by omega)) (hnd (idx + 2) (by omega))
      by_cases h1ge3 : 3 ≤ |Q s (idx + 1)|
      · have h := step_ge3 (i := idx) hdet h1ge3
        constructor <;> linarith
      · have h1eq2 : |Q s (idx + 1)| = 2 := by omega
        by_cases h2ge3 : 3 ≤ |Q s (idx + 2)|
        · have h := step_q2_ge3 (i := idx) hdet h1eq2 h2ge3
          constructor <;> linarith
        · have h2eq2 : |Q s (idx + 2)| = 2 := by omega
          have h := step_q2_q2 (i := idx) hdet h1eq2 h2eq2
          have hA2 : pellZA (m + 2) = 5 * pellZA (m + 1) + pellZB m := rfl
          have hB2 : pellZB (m + 2) = 24 * pellZA (m + 1) + 5 * pellZB m := rfl
          constructor <;> linarith

/-- Every sorted eligible `dim-2` basis (`s.u.norm ≤ s.v.norm < 2^35`) terminates in at most
14 total rounds (i.e. `r < 14` nonterminal rounds followed by a terminal round at index `r`). -/
theorem terminates_sorted_lt_14 {s : GState} (hdet : s.u.det s.v ≠ 0)
    (hsorted : s.u.norm ≤ s.v.norm) (hv : s.v.norm < 2 ^ 35) :
    ∃ r < 14, (∀ j < r, (GState.iter j s).done = false) ∧ (GState.iter r s).done = true := by
  by_cases hex : ∃ r < 14, (GState.iter r s).done = true
  · classical
    let r := Nat.find hex
    have hr := Nat.find_spec hex
    refine ⟨r, hr.1, ?_, hr.2⟩
    intro j hj
    have hnot : ¬ (j < 14 ∧ (GState.iter j s).done = true) := Nat.find_min hex hj
    cases hdj : (GState.iter j s).done
    · rfl
    · exact False.elim (hnot ⟨by omega, hdj⟩)
  · exfalso
    have hnd : ∀ j < 14, (GState.iter j s).done = false := by
      intro j hj
      cases hdj : (GState.iter j s).done
      · rfl
      · exact False.elim (hex ⟨j, hj, hdj⟩)
    have ⟨hN0, _⟩ := pellZ_invariant hdet hnd 13 (le_refl 13)
    have ⟨hN1, hB1⟩ := pellZ_invariant hdet hnd 12 (by decide)
    have hA13 : pellZA 13 = 19577194573 := by decide
    have hA12 : pellZA 12 = 3358915562 := by decide
    have hB12 : pellZB 12 = 16218279009 := by decide
    rw [hA13] at hN0
    rw [hA12] at hN1
    rw [hB12] at hB1
    change 19577194573 ≤ N s 0 at hN0
    change 3358915562 ≤ N s 1 at hN1
    change 16218279009 ≤ 5 * N s 1 - N s 2 at hB1
    -- Identity for M0 = s.v.norm: M0 = N 1 + Q 0^2 * N 0 + 2 * Q 0 * D 1
    have hM0_id : s.v.norm = N s 1 + Q s 0 ^ 2 * N s 0 + 2 * Q s 0 * D s 1 := by
      have h1 : N s 1 = s.v.norm - 2 * Q s 0 * D s 0 + Q s 0 ^ 2 * N s 0 := by
        unfold N D Q; change s.v'.norm = _; rw [GState.v', Vec2.norm_subMul]; rfl
      have h2 : D s 1 = D s 0 - Q s 0 * N s 0 := dot_next_eq s 0
      rw [h1, h2]; ring
    have hdot1 : |2 * D s 1| ≤ N s 0 := dot_bound_of_succ hdet 0
    have hN0_pos : 0 < N s 0 := N_pos hdet 0
    have hN1_pos : 0 < N s 1 := N_pos hdet 1
    have hN1_lt : N s 1 < N s 0 := N_gt_next (hnd 0 (by omega))
    have hq1_ge2 : 2 ≤ |Q s 1| := abs_Q_ge_two hdet (hnd 0 (by omega)) (hnd 1 (by omega))
    by_cases hq0_ge2 : 2 ≤ |Q s 0|
    · have hq0_sq : Q s 0 ^ 2 = |Q s 0| ^ 2 := (sq_abs _).symm
      have habs : |2 * Q s 0 * D s 1| ≤ |Q s 0| * N s 0 := by
        rw [show 2 * Q s 0 * D s 1 = Q s 0 * (2 * D s 1) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hdot1 (abs_nonneg _)
      have hprod : -(|Q s 0| * N s 0) ≤ 2 * Q s 0 * D s 1 := (abs_le.mp habs).1
      have hq_quad : 2 ≤ |Q s 0| ^ 2 - |Q s 0| := by nlinarith
      have hmul : 2 * N s 0 ≤ (|Q s 0| ^ 2 - |Q s 0|) * N s 0 :=
        mul_le_mul_of_nonneg_right hq_quad (by omega)
      nlinarith
    · have hq0_cases : Q s 0 = -1 ∨ Q s 0 = 0 ∨ Q s 0 = 1 := by
        rw [not_le, abs_lt] at hq0_ge2; omega
      rcases hq0_cases with hq0 | hq0 | hq0
      · -- Q 0 = -1
        rw [hq0] at hM0_id
        have hM0_ge : N s 0 ≤ s.v.norm := hsorted
        have hD1_nonpos : D s 1 ≤ 0 := by
          have h3 : 3 * N s 1 ≤ 2 * |D s 1| := (roundAway_abs_ge_two_iff hN1_pos).mp hq1_ge2
          by_contra hpos
          rw [abs_of_pos (by omega)] at h3
          nlinarith
        have hD1_abs : -D s 1 = |D s 1| := (abs_of_nonpos hD1_nonpos).symm
        by_cases hq1_ge3 : 3 ≤ |Q s 1|
        · have h5 : 5 * N s 1 ≤ 2 * |D s 1| := (roundAway_abs_ge_three_iff hN1_pos).mp hq1_ge3
          nlinarith
        · have hq1_eq2 : |Q s 1| = 2 := by omega
          have hid0 := norm_identity s 0
          have hq1_sq : Q s 1 ^ 2 = 4 := by rw [← sq_abs, hq1_eq2]; norm_num
          rw [hq1_sq] at hid0
          have hnext1 : D s 2 = D s 1 - Q s 1 * N s 1 := dot_next_eq s 1
          have hrem1 : |2 * D s 2| ≤ N s 1 := dot_bound_of_succ hdet 1
          rw [abs_le] at hrem1
          have hq1_neg2 : Q s 1 = -2 := by
            rcases (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq1_eq2 with h | h
            · rw [h] at hnext1; omega
            · exact h
          rw [hq1_neg2] at hid0 hnext1
          -- 2 * (-D s 1) = (N s 0 + 4 * N s 1 - N s 2) / 2 => 4 * (-D s 1) = N s 0 + 4 * N s 1 - N s 2
          have h4D : 4 * (-D s 1) = N s 0 + 4 * N s 1 - N s 2 := by linarith
          nlinarith
      · -- Q 0 = 0 => s.v.norm = N s 1 < N s 0 ≤ s.v.norm
        rw [hq0] at hM0_id
        change s.u.norm ≤ s.v.norm at hsorted
        change N s 0 ≤ s.v.norm at hsorted
        nlinarith
      · -- Q 0 = 1
        rw [hq0] at hM0_id
        have hM0_ge : N s 0 ≤ s.v.norm := hsorted
        have hD1_nonneg : 0 ≤ D s 1 := by
          have h3 : 3 * N s 1 ≤ 2 * |D s 1| := (roundAway_abs_ge_two_iff hN1_pos).mp hq1_ge2
          by_contra hneg
          rw [abs_of_neg (by omega)] at h3
          nlinarith
        have hD1_abs : D s 1 = |D s 1| := (abs_of_nonneg hD1_nonneg).symm
        by_cases hq1_ge3 : 3 ≤ |Q s 1|
        · have h5 : 5 * N s 1 ≤ 2 * |D s 1| := (roundAway_abs_ge_three_iff hN1_pos).mp hq1_ge3
          nlinarith
        · have hq1_eq2 : |Q s 1| = 2 := by omega
          have hid0 := norm_identity s 0
          have hq1_sq : Q s 1 ^ 2 = 4 := by rw [← sq_abs, hq1_eq2]; norm_num
          rw [hq1_sq] at hid0
          have hnext1 : D s 2 = D s 1 - Q s 1 * N s 1 := dot_next_eq s 1
          have hrem1 : |2 * D s 2| ≤ N s 1 := dot_bound_of_succ hdet 1
          rw [abs_le] at hrem1
          have hq1_pos2 : Q s 1 = 2 := by
            rcases (abs_eq (by decide : (0 : Int) ≤ 2)).mp hq1_eq2 with h | h
            · exact h
            · rw [h] at hnext1; omega
          rw [hq1_pos2] at hid0 hnext1
          have h4D : 4 * D s 1 = N s 0 + 4 * N s 1 - N s 2 := by linarith
          nlinarith

end HermiteSVP.Gauss37
