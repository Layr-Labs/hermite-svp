import Submission.Gauss

namespace HermiteSVP.Gauss35

structure GState where
  u : Vec2
  v : Vec2

def GState.q (s : GState) : Int := roundAway (s.u.dot s.v) s.u.norm
def GState.vNext (s : GState) : Vec2 := s.v.subMul s.q s.u
def GState.done (s : GState) : Prop := s.u.norm ≤ s.vNext.norm
def GState.next (s : GState) : GState := ⟨s.vNext, s.u⟩

def iterState (s0 : GState) : Nat → GState
  | 0 => s0
  | n + 1 => (iterState s0 n).next

theorem iterState_det_abs (s0 : GState) (n : Nat) :
    |(iterState s0 n).u.det (iterState s0 n).v| = |s0.u.det s0.v| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change |(iterState s0 n).vNext.det (iterState s0 n).u| = _
    rw [Vec2.det_swap, abs_neg, GState.vNext, Vec2.det_subMul, ih]

theorem iterState_u_norm_pos {s0 : GState} (hdet : s0.u.det s0.v ≠ 0) (n : Nat) :
    0 < (iterState s0 n).u.norm := by
  have hd : |(iterState s0 n).u.det (iterState s0 n).v| ≠ 0 := by
    rw [iterState_det_abs]; exact abs_ne_zero.mpr hdet
  have hnn := (iterState s0 n).u.norm_nonneg
  by_contra hle
  have h0 : (iterState s0 n).u.norm = 0 := by omega
  obtain ⟨hx, hy⟩ := (Vec2.norm_eq_zero_iff _).mp h0
  have : (iterState s0 n).u.det (iterState s0 n).v = 0 := by unfold Vec2.det; rw [hx, hy]; ring
  rw [this, abs_zero] at hd
  exact hd rfl

theorem iterState_reduced_prev {s0 : GState} (hdet : s0.u.det s0.v ≠ 0) (n : Nat) :
    |2 * (iterState s0 (n + 1)).u.dot (iterState s0 (n + 1)).v| ≤ (iterState s0 (n + 1)).v.norm := by
  change |2 * (iterState s0 n).vNext.dot (iterState s0 n).u| ≤ (iterState s0 n).u.norm
  rw [Vec2.dot_comm, GState.vNext, Vec2.dot_subMul]
  exact roundAway_rem_bound (iterState_u_norm_pos hdet n)

/-- Every nonterminal round `i ≥ 1` (assuming round `i - 1` was also nonterminal) has `|q_i| ≥ 2`. -/
theorem nonterminal_q_ge2 {s0 : GState} (hdet : s0.u.det s0.v ≠ 0) {j : Nat}
    (hnd_prev : ¬ (iterState s0 j).done) (hnd : ¬ (iterState s0 (j + 1)).done) :
    2 ≤ |(iterState s0 (j + 1)).q| := by
  set s := iterState s0 (j + 1)
  have hnu : 0 < s.u.norm := iterState_u_norm_pos hdet (j + 1)
  have hprev : |2 * s.u.dot s.v| ≤ s.v.norm := iterState_reduced_prev hdet j
  have hlt_u : s.u.norm < s.v.norm := not_le.mp hnd_prev
  have hlt : s.vNext.norm < s.u.norm := not_le.mp hnd
  apply roundAway_abs_ge2 hnu
  by_contra hlt3
  have hlt3' : 2 * |s.u.dot s.v| < 3 * s.u.norm := by omega
  set dot := s.u.dot s.v
  set nu := s.u.norm
  set nv := s.v.norm
  have hnv : s.vNext.norm = nv - s.q * (2 * dot - s.q * nu) := Vec2.norm_subMul s.u s.v s.q
  have hq_abs : |s.q| ≤ 1 := by
    have h1 : |2 * s.q * nu| ≤ |2 * dot| + |2 * (dot - s.q * nu)| := by
      have : 2 * s.q * nu = 2 * dot - 2 * (dot - s.q * nu) := by ring
      rw [this]; exact abs_sub _ _
    have h2 : |2 * (dot - s.q * nu)| ≤ nu := roundAway_rem_bound hnu
    have h2dot : |2 * dot| = 2 * |dot| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
    have h3 : |2 * s.q * nu| < 4 * nu := by linarith
    have h4 : |2 * s.q * nu| = 2 * |s.q| * nu := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2), abs_of_pos hnu]
    rw [h4] at h3
    nlinarith
  have hq_cases : s.q = 0 ∨ s.q = 1 ∨ s.q = -1 := by rw [abs_le] at hq_abs; omega
  rw [abs_le] at hprev
  rcases hq_cases with hq0 | hq1 | hqm1
  · rw [hq0] at hnv; linarith
  · rw [hq1] at hnv; linarith
  · rw [hqm1] at hnv; linarith

/-- Two-component Pell recurrence. -/
def pellA : Nat → Int
  | 0 => 2
  | 1 => 9
  | k + 2 => 5 * pellA (k + 1) + pellB k
where
  pellB : Nat → Int
  | 0 => 9
  | 1 => 43
  | k + 2 => 24 * pellA (k + 1) + 5 * pellB k

private theorem pell_35_169 (k : Nat) (hk : k ≤ 12) :
    pellA (k + 2) ≤ 35 * pellA k ∧ pellA.pellB (k + 2) ≤ 169 * pellA k := by
  interval_cases k <;> norm_num [pellA, pellA.pellB]

/-- Algebraic step relations at round `i = j + 1` with `q = |(iterState s0 i).q| ≥ 2`. -/
private theorem round_relation {s0 : GState} (hdet : s0.u.det s0.v ≠ 0) (j : Nat)
    (_hq2 : 2 ≤ |(iterState s0 (j + 1)).q|) :
    let Nprev := (iterState s0 j).u.norm
    let Ncur := (iterState s0 (j + 1)).u.norm
    let Nnext := (iterState s0 (j + 2)).u.norm
    let qabs := |(iterState s0 (j + 1)).q|
    let sgn : Int := if 0 ≤ (iterState s0 (j + 1)).q then 1 else -1
    let s := sgn * (2 * (iterState s0 (j + 1)).u.dot (iterState s0 (j + 2)).u)
    Nprev = qabs^2 * Ncur + Nnext + qabs * s ∧
    |s| ≤ Ncur ∧
    2 * qabs * Ncur + s ≤ Nprev ∧
    2 ∣ s := by
  intro Nprev Ncur Nnext qabs sgn s
  set st := iterState s0 (j + 1)
  have hu_prev : (iterState s0 j).u = st.v := rfl
  have hu_next : (iterState s0 (j + 2)).u = st.vNext := rfl
  have hsq : sgn^2 = 1 := by dsimp only [sgn]; split <;> norm_num
  have hq_eq : st.q = sgn * qabs := by
    dsimp only [sgn, qabs]
    split
    · rw [abs_of_nonneg (by assumption)]; ring
    · rw [abs_of_neg (by omega)]; ring
  have hq2_eq : st.q^2 = qabs^2 := sq_abs st.q |>.symm
  have hv_eq : st.v = ⟨st.vNext.x + st.q * st.u.x, st.vNext.y + st.q * st.u.y⟩ := by
    cases hv : st.v
    simp only [GState.vNext, Vec2.subMul, hv, Vec2.mk.injEq]
    constructor <;> ring
  have hNprev : Nprev = qabs^2 * Ncur + Nnext + qabs * s := by
    dsimp only [Nprev, Ncur, Nnext, s]
    rw [hu_prev, hu_next]
    have hexp : st.v.norm = st.q^2 * st.u.norm + st.vNext.norm +
        st.q * (2 * st.u.dot st.vNext) := by
      rw [hv_eq]; unfold Vec2.norm Vec2.dot; ring
    rw [hexp, hq2_eq]
    have hmul : st.q * (2 * st.u.dot st.vNext) = qabs * (sgn * (2 * st.u.dot st.vNext)) := by
      rw [hq_eq]; ring
    linarith
  have hs_abs : |s| ≤ Ncur := by
    dsimp only [s]
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split <;> norm_num
    rw [abs_mul, hsgn_abs, one_mul, hu_next, GState.vNext, Vec2.dot_subMul]
    exact roundAway_rem_bound (iterState_u_norm_pos hdet (j + 1))
  have hprev_red : 2 * qabs * Ncur + s ≤ Nprev := by
    have hred := iterState_reduced_prev hdet j
    have hdot_id : 2 * st.u.dot st.v = sgn * (2 * qabs * Ncur + s) := by
      dsimp only [Ncur, s]
      rw [hu_next, hv_eq]
      have h1 : 2 * st.u.dot ⟨st.vNext.x + st.q * st.u.x, st.vNext.y + st.q * st.u.y⟩ =
          2 * st.q * st.u.norm + 2 * st.u.dot st.vNext := by
        unfold Vec2.dot Vec2.norm; ring
      rw [h1, hq_eq]
      have h2 : sgn * (sgn * (2 * st.u.dot st.vNext)) = 2 * st.u.dot st.vNext := by
        calc sgn * (sgn * (2 * st.u.dot st.vNext)) = sgn^2 * (2 * st.u.dot st.vNext) := by ring
          _ = 1 * (2 * st.u.dot st.vNext) := by rw [hsq]
          _ = 2 * st.u.dot st.vNext := one_mul _
      linarith [show 2 * (sgn * qabs) * st.u.norm = sgn * (2 * qabs * st.u.norm) by ring]
    have habs_le : |2 * qabs * Ncur + s| ≤ Nprev := by
      have h1 : |2 * st.u.dot st.v| ≤ Nprev := hred
      rw [hdot_id, abs_mul, show |sgn| = 1 by dsimp only [sgn]; split <;> norm_num, one_mul] at h1
      exact h1
    exact (abs_le.mp habs_le).2
  have hs_even : 2 ∣ s := ⟨sgn * (st.u.dot (iterState s0 (j + 2)).u), by dsimp only [s]; ring⟩
  exact ⟨hNprev, hs_abs, hprev_red, hs_even⟩

private lemma quad_step_ge6 {Nprev Ncur Nnext q s : Int}
    (hcur : 1 ≤ Ncur) (hq : 3 ≤ q) (hs : |s| ≤ Ncur)
    (hrel : Nprev = q^2 * Ncur + Nnext + q * s) :
    6 * Ncur + Nnext ≤ Nprev := by
  have hs1 : -Ncur ≤ s := (abs_le.mp hs).1
  have h1 : (q^2 - q) * Ncur ≤ q^2 * Ncur + q * s := by nlinarith
  have h2 : 6 ≤ q^2 - q := by nlinarith
  nlinarith

private lemma step_ge4 {Nprev Ncur Nnext q s : Int}
    (hcur : 1 ≤ Ncur) (hnext : 1 ≤ Nnext) (hq : 2 ≤ q) (hs : |s| ≤ Ncur)
    (hrel : Nprev = q^2 * Ncur + Nnext + q * s)
    (hred : 2 * q * Ncur + s ≤ Nprev) :
    4 * Ncur - Nnext ≤ Nprev := by
  by_cases h3 : 3 ≤ q
  · have := quad_step_ge6 hcur h3 hs hrel; linarith
  · have h2 : q = 2 := by omega
    rw [h2] at hrel hred
    linarith

private lemma step_q2_q3 {N0 N1 N2 N3 q2 s1 s2 : Int}
    (hN2 : 1 ≤ N2) (hN3 : 1 ≤ N3) (hq2 : 3 ≤ q2) (hs2 : |s2| ≤ N2)
    (hrel1 : N0 = 4 * N1 + N2 + 2 * s1)
    (hrel2 : N1 = q2^2 * N2 + N3 + q2 * s2)
    (hs1 : s1 = 2 * q2 * N2 + s2) :
    35 * N2 ≤ N0 ∧ 169 * N2 ≤ 5 * N0 - N1 := by
  have hs2_lo : -N2 ≤ s2 := (abs_le.mp hs2).1
  have hN0 : N0 = (4 * q2^2 + 4 * q2 + 1) * N2 + 4 * N3 + (4 * q2 + 2) * s2 := by linarith
  have hB : 5 * N0 - N1 = (19 * q2^2 + 20 * q2 + 5) * N2 + 19 * N3 + (19 * q2 + 10) * s2 := by linarith
  constructor
  · have h2 : (4 * q2 + 2) * (-N2) ≤ (4 * q2 + 2) * s2 := mul_le_mul_of_nonneg_left hs2_lo (by omega)
    have h3 : 35 ≤ 4 * q2^2 - 1 := by nlinarith
    nlinarith
  · have h2 : (19 * q2 + 10) * (-N2) ≤ (19 * q2 + 10) * s2 := mul_le_mul_of_nonneg_left hs2_lo (by omega)
    have h3 : 169 ≤ 19 * q2^2 + q2 - 5 := by nlinarith
    nlinarith

/-- For any eligible 2×2 basis (`u.norm < 2^35`), unsorted-entry Gauss terminates in `< 15` rounds
(i.e. at most 14 nonterminal rounds + 1 terminal round). -/
theorem terminates_lt_15 {s0 : GState} (hdet : s0.u.det s0.v ≠ 0) (hu0 : s0.u.norm < 2^35) :
    ∃ r < 15, (iterState s0 r).done ∧ ∀ i < r, ¬ (iterState s0 i).done := by
  by_contra hnone
  have hall : ∀ i < 15, ¬ (iterState s0 i).done := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hdone
      exact hnone ⟨i, hi, hdone, fun j hj => ih j hj (by omega)⟩
  let N : Nat → Int := fun i => (iterState s0 i).u.norm
  have hN_pos : ∀ i, 1 ≤ N i := fun i => iterState_u_norm_pos hdet i
  have hN_dec : ∀ i < 15, N (i + 1) < N i := fun i hi => not_le.mp (hall i hi)
  have hq_ge2 : ∀ j < 14, 2 ≤ |(iterState s0 (j + 1)).q| := fun j hj =>
    nonterminal_q_ge2 hdet (hall j (by omega)) (hall (j + 1) (by omega))
  -- Main Pell induction for k ≤ 14: pellA k ≤ N (14 - k) ∧ pellB k ≤ 5 * N (14 - k) - N (15 - k)
  have hpell : ∀ k ≤ 14, pellA k ≤ N (14 - k) ∧ pellA.pellB k ≤ 5 * N (14 - k) - N (15 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 =>
        have h15 : 1 ≤ N 15 := hN_pos 15
        have h14 : N 15 < N 14 := hN_dec 14 (by omega)
        simp only [pellA, pellA.pellB, Nat.sub_zero]
        omega
      | 1 =>
        have h15 : 1 ≤ N 15 := hN_pos 15
        have h14 : N 15 < N 14 := hN_dec 14 (by omega)
        obtain ⟨hrel, hs_abs, hred, hs_even⟩ := round_relation hdet 13 (hq_ge2 13 (by omega))
        set q := |(iterState s0 14).q|
        have hq2 : 2 ≤ q := hq_ge2 13 (by omega)
        change pellA 1 ≤ N 13 ∧ pellA.pellB 1 ≤ 5 * N 13 - N 14
        simp only [pellA, pellA.pellB]
        by_cases hq3 : 3 ≤ q
        · have hN13 : 6 * N 14 + N 15 ≤ N 13 := quad_step_ge6 (hN_pos 14) hq3 hs_abs hrel
          omega
        · have hqeq : q = 2 := by omega
          rw [hqeq] at hrel hred
          set s := (if 0 ≤ (iterState s0 14).q then (1 : Int) else -1) *
            (2 * (iterState s0 14).u.dot (iterState s0 15).u)
          have hs_ge : -N 15 ≤ s := by linarith
          by_cases hN14_eq : N 14 = 2
          · have hN15_eq : N 15 = 1 := by omega
            obtain ⟨m, hm⟩ := hs_even
            have hs0 : 0 ≤ s := by omega
            have h13 : 9 ≤ N 13 := by linarith
            omega
          · have hN14_ge3 : 3 ≤ N 14 := by omega
            have h13 : 4 * N 14 - N 15 ≤ N 13 := by linarith
            omega
      | k + 2 =>
        have hk12 : k ≤ 12 := by omega
        obtain ⟨hAk, hBk⟩ := ih k (by omega) (by omega)
        obtain ⟨hAk1, hBk1⟩ := ih (k + 1) (by omega) (by omega)
        set i := 12 - k
        have hi_eq1 : 14 - (k + 2) = i := by omega
        have hi_eq2 : 14 - (k + 1) = i + 1 := by omega
        have hi_eq3 : 14 - k = i + 2 := by omega
        have hi_eq4 : 15 - k = i + 3 := by omega
        have hi_eq5 : 15 - (k + 2) = i + 1 := by omega
        rw [hi_eq1, hi_eq5]
        rw [hi_eq2] at hAk1
        rw [hi_eq3] at hAk hBk
        rw [hi_eq4] at hBk
        obtain ⟨hrel1, hs1_abs, hred1, _⟩ := round_relation hdet i (hq_ge2 i (by omega))
        obtain ⟨hrel2, hs2_abs, hred2, _⟩ := round_relation hdet (i + 1) (hq_ge2 (i + 1) (by omega))
        set q1 := |(iterState s0 (i + 1)).q|
        set q2 := |(iterState s0 (i + 2)).q|
        have hq1_ge2 : 2 ≤ q1 := hq_ge2 i (by omega)
        have hq2_ge2 : 2 ≤ q2 := hq_ge2 (i + 1) (by omega)
        set s1 := (if 0 ≤ (iterState s0 (i + 1)).q then (1 : Int) else -1) *
          (2 * (iterState s0 (i + 1)).u.dot (iterState s0 (i + 2)).u)
        set s2 := (if 0 ≤ (iterState s0 (i + 2)).q then (1 : Int) else -1) *
          (2 * (iterState s0 (i + 2)).u.dot (iterState s0 (i + 3)).u)
        have hN2_ge4 : 4 * N (i + 2) - N (i + 3) ≤ N (i + 1) :=
          step_ge4 (hN_pos (i + 2)) (hN_pos (i + 3)) hq2_ge2 hs2_abs hrel2 hred2
        -- Case A: q1 ≥ 3
        by_cases hq1_3 : 3 ≤ q1
        · have hNi : 6 * N (i + 1) + N (i + 2) ≤ N i := quad_step_ge6 (hN_pos (i + 1)) hq1_3 hs1_abs hrel1
          have hNi' : 5 * N (i + 1) + (5 * N (i + 2) - N (i + 3)) ≤ N i := by linarith
          simp only [pellA, pellA.pellB]
          constructor <;> linarith
        · -- q1 = 2!
          have hq1_eq : q1 = 2 := by omega
          rw [hq1_eq] at hrel1 hred1
          have hs1_eq : s1 = 2 * q2 * N (i + 2) + s2 := by
            set st2 := iterState s0 (i + 2)
            set sgn2 : Int := if 0 ≤ st2.q then 1 else -1
            have hsq2 : sgn2^2 = 1 := by dsimp only [sgn2]; split <;> norm_num
            have hq2_id : st2.q = sgn2 * q2 := by
              dsimp only [sgn2, q2, st2]; split
              · rw [abs_of_nonneg (by assumption)]; ring
              · rw [abs_of_neg (by omega)]; ring
            have hv2 : st2.v = ⟨st2.vNext.x + st2.q * st2.u.x, st2.vNext.y + st2.q * st2.u.y⟩ := by
              cases hv : st2.v
              simp only [GState.vNext, Vec2.subMul, hv, Vec2.mk.injEq]
              constructor <;> ring
            have hdot : 2 * (iterState s0 (i + 1)).u.dot (iterState s0 (i + 2)).u =
                sgn2 * (2 * q2 * N (i + 2) + s2) := by
              change 2 * st2.v.dot st2.u = sgn2 * (2 * q2 * st2.u.norm + sgn2 * (2 * st2.u.dot st2.vNext))
              rw [hv2]
              have h1 : 2 * (⟨st2.vNext.x + st2.q * st2.u.x, st2.vNext.y + st2.q * st2.u.y⟩ : Vec2).dot st2.u =
                  2 * st2.q * st2.u.norm + 2 * st2.u.dot st2.vNext := by
                unfold Vec2.dot Vec2.norm; ring
              rw [h1, hq2_id]
              have h2 : sgn2 * (sgn2 * (2 * st2.u.dot st2.vNext)) = 2 * st2.u.dot st2.vNext := by
                calc sgn2 * (sgn2 * (2 * st2.u.dot st2.vNext)) = sgn2^2 * (2 * st2.u.dot st2.vNext) := by ring
                  _ = 1 * (2 * st2.u.dot st2.vNext) := by rw [hsq2]
                  _ = 2 * st2.u.dot st2.vNext := one_mul _
              linarith [show 2 * (sgn2 * q2) * st2.u.norm = sgn2 * (2 * q2 * st2.u.norm) by ring]
            have hpos_rhs : 3 * N (i + 2) ≤ 2 * q2 * N (i + 2) + s2 := by
              have hlo : -N (i + 2) ≤ s2 := (abs_le.mp hs2_abs).1
              have h4 : 4 * N (i + 2) ≤ 2 * q2 * N (i + 2) := by
                have := mul_le_mul_of_nonneg_right (show (4 : Int) ≤ 2 * q2 by omega) (by have := hN_pos (i + 2); omega : 0 ≤ N (i + 2))
                linarith
              linarith
            have habs_s1 : |s1| = 2 * q2 * N (i + 2) + s2 := by
              dsimp only [s1]
              rw [hdot, abs_mul, abs_mul,
                show |(if 0 ≤ (iterState s0 (i + 1)).q then (1 : Int) else -1)| = 1 by split <;> norm_num,
                show |sgn2| = 1 by dsimp only [sgn2]; split <;> norm_num,
                one_mul, one_mul, abs_of_pos (by have := hN_pos (i + 2); linarith)]
            have hs1_ge : -N (i + 2) ≤ s1 := by linarith
            have hN2p : 0 < N (i + 2) := hN_pos (i + 2)
            rcases abs_cases s1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
          by_cases hq2_3 : 3 ≤ q2
          · obtain ⟨hNi_35, hB_169⟩ := step_q2_q3 (N0 := N i) (hN_pos (i + 2)) (hN_pos (i + 3)) hq2_3 hs2_abs
              (by linarith) hrel2 hs1_eq
            obtain ⟨h35, h169⟩ := pell_35_169 k hk12
            constructor <;> linarith
          · have hq2_eq : q2 = 2 := by omega
            rw [hq2_eq] at hrel2 hs1_eq
            have hNi_eq : N i = 5 * N (i + 1) + (5 * N (i + 2) - N (i + 3)) := by linarith
            simp only [pellA, pellA.pellB]
            constructor <;> linarith
  obtain ⟨h14, _⟩ := hpell 14 le_rfl
  have hval : pellA 14 = 82595232774 := by norm_num [pellA, pellA.pellB]
  have hN0 : N 0 = s0.u.norm := rfl
  simp only [Nat.sub_self, hval, hN0] at h14
  omega

end HermiteSVP.Gauss35
