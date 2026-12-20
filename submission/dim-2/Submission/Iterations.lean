import Submission.Gauss

namespace HermiteSVP.PingPong54

open HermiteSVP.Gauss35

/-- One Gauss reduction step: `v' = v - roundAway(u·v, ‖u‖²) · u`. -/
def gaussNext (u v : Vec2) : Vec2 := v.subMul (roundAway (u.dot v) u.norm) u

/-- `NontermRounds r u v` holds when `r` consecutive Gauss steps starting from `(u, v)`
all strictly decrease the norm (`v'.norm < u.norm`). -/
def NontermRounds : Nat → Vec2 → Vec2 → Prop
  | 0, _, _ => True
  | r + 1, u, v =>
      0 < u.norm ∧ (gaussNext u v).norm < u.norm ∧ NontermRounds r (gaussNext u v) u

/-- Two-component `ℤ²` Pell lower-bound sequence `(A_j, B_j)` for `(N_j, 5·N_j - N_{j-1})`. -/
def pellAB : Nat → Int × Int
  | 0 => (1, 0)
  | 1 => (2, 9)
  | 2 => (13, 63)
  | n + 3 =>
      let aPrev := (pellAB (n + 2)).1
      let bPrev2 := (pellAB (n + 1)).2
      let a := 5 * aPrev + bPrev2
      (a, 5 * a - aPrev)

/-- In `ℤ²`, no vector has squared norm `3`. -/
private lemma norm_ne_three (w : Vec2) : w.norm ≠ 3 := by
  unfold Vec2.norm
  intro h
  have hx : w.x ^ 2 ≤ 3 := by nlinarith [sq_nonneg w.y]
  have hy : w.y ^ 2 ≤ 3 := by nlinarith [sq_nonneg w.x]
  have hx1 : -1 ≤ w.x := by nlinarith
  have hx2 : w.x ≤ 1 := by nlinarith
  have hy1 : -1 ≤ w.y := by nlinarith
  have hy2 : w.y ≤ 1 := by nlinarith
  rcases w with ⟨wx, wy⟩; dsimp only at hx1 hx2 hy1 hy2 h
  interval_cases wx <;> interval_cases wy <;> omega

private lemma norm_pos_of_det_ne_zero {u v : Vec2} (h : u.det v ≠ 0) : 1 ≤ u.norm := by
  unfold Vec2.norm
  by_contra hlt
  have hx : u.x = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  have hy : u.y = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y]
  apply h; unfold Vec2.det; rw [hx, hy]; ring

private lemma norm_subMul_expand (u v : Vec2) (q : Int) :
    v.norm = q^2 * u.norm + (v.subMul q u).norm + q * (2 * u.dot (v.subMul q u)) := by
  have h1 := Vec2.norm_subMul u v q
  have h2 := Vec2.dot_subMul u v q
  linarith [show q * (2 * u.dot (v.subMul q u)) = q * (2 * u.dot v - 2 * q * u.norm) by rw [h2]; ring,
    show q * (2 * u.dot v - q * u.norm) = q * (2 * u.dot v - 2 * q * u.norm) + q^2 * u.norm by ring]

private lemma d2_expand (u v : Vec2) (q : Int) :
    2 * u.dot v = 2 * q * u.norm + 2 * u.dot (v.subMul q u) := by
  have h := Vec2.dot_subMul u v q
  linarith

/-- Any nonterminal step after a reduced-dot step (`|2·u·v| ≤ v.norm`) has `|q| ≥ 2`. -/
private lemma abs_q_ge_two {u v : Vec2} (hnu : 0 < u.norm) (huv : u.norm ≤ v.norm)
    (hd_nv : |2 * u.dot v| ≤ v.norm) (hlt : (gaussNext u v).norm < u.norm) :
    2 ≤ |roundAway (u.dot v) u.norm| := by
  set q := roundAway (u.dot v) u.norm
  have hnv : (gaussNext u v).norm = v.norm - q * (2 * u.dot v - q * u.norm) :=
    Vec2.norm_subMul u v q
  by_contra hlt2
  have hq : q = -1 ∨ q = 0 ∨ q = 1 := by
    have := abs_le.mp (show |q| ≤ 1 by omega)
    omega
  have hd := abs_le.mp hd_nv
  rcases hq with h | h | h
  · rw [h] at hnv; nlinarith
  · rw [h] at hnv; nlinarith
  · rw [h] at hnv; nlinarith

/-- Base case `k = 0`: one nonterminal step `(u, v) → v'` with `|2·u·v| ≤ v.norm`, `u.norm < v.norm`,
`u.det v ≠ 0` forces `u.norm ≥ 2`, `5·u.norm - v'.norm ≥ 9`, `v.norm ≥ 13`, and `5·v.norm - u.norm ≥ 63`. -/
private lemma pell_base {u v : Vec2} (hdet : u.det v ≠ 0)
    (hd_nv : |2 * u.dot v| ≤ v.norm) (hlt_uv : u.norm < v.norm)
    (h1 : NontermRounds 1 u v) :
    2 ≤ u.norm ∧ 9 ≤ 5 * u.norm - (gaussNext u v).norm ∧
    13 ≤ v.norm ∧ 63 ≤ 5 * v.norm - u.norm := by
  obtain ⟨hnu_pos, hv'_lt, _⟩ := h1
  set q := roundAway (u.dot v) u.norm
  set v' := gaussNext u v
  have hdet' : u.det v' ≠ 0 := by dsimp only [v', gaussNext]; rw [Vec2.det_subMul]; exact hdet
  have hv'_pos : 1 ≤ v'.norm := by
    have hsw : v'.det u ≠ 0 := by rw [Vec2.det_swap]; exact neg_ne_zero.mpr hdet'
    exact norm_pos_of_det_ne_zero hsw
  have hnu2 : 2 ≤ u.norm := by omega
  have h5u : 9 ≤ 5 * u.norm - v'.norm := by
    by_cases h2 : u.norm = 2
    · omega
    · have hne3 := norm_ne_three u
      omega
  have hq2 : 2 ≤ |q| := abs_q_ge_two hnu_pos (le_of_lt hlt_uv) hd_nv hv'_lt
  have hrem : |2 * u.dot v'| ≤ u.norm := by
    have h := roundAway_rem_bound (dot := u.dot v) hnu_pos
    have hd := Vec2.dot_subMul u v q
    dsimp only [v', gaussNext, q] at hd ⊢
    rwa [hd]
  have hexp := norm_subMul_expand u v q
  have hdexp := d2_expand u v q
  have hd_le := abs_le.mp hd_nv
  have hrem_le := abs_le.mp hrem
  -- Bound v.norm and 5*v.norm - u.norm
  by_cases hq3 : 3 ≤ |q|
  · -- |q| ≥ 3: v.norm ≥ 6*u.norm + v'.norm ≥ 13, 5*v.norm - u.norm ≥ 29*u.norm + 5*v'.norm ≥ 63!
    have hq_prod : q * (2 * u.dot v') ≥ -(|q| * u.norm) := by
      have : |q * (2 * u.dot v')| ≤ |q| * u.norm := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrem (abs_nonneg q)
      linarith [(abs_le.mp this).1]
    have hq_sq : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
    have hnv_ge : 6 * u.norm + v'.norm ≤ v.norm := by
      have h6 : 6 ≤ |q| ^ 2 - |q| := by nlinarith
      have : 6 * u.norm ≤ (|q| ^ 2 - |q|) * u.norm := by nlinarith
      change v.norm = q^2 * u.norm + v'.norm + q * (2 * u.dot v') at hexp
      nlinarith
    exact ⟨hnu2, h5u, by omega, by omega⟩
  · -- |q| = 2
    have hq_eq : |q| = 2 := by omega
    have hq_cases : q = 2 ∨ q = -2 := by
      rcases (abs_eq (by omega : (0 : Int) ≤ 2)).mp hq_eq with h | h
      · exact Or.inl h
      · exact Or.inr h
    by_cases hnu_eq2 : u.norm = 2
    · -- u.norm = 2, v'.norm = 1 => Lagrange gives (u.dot v')^2 + (u.det v')^2 = 2 => |u.dot v'| = 1!
      have hv'_eq1 : v'.norm = 1 := by omega
      have hlag := Vec2.lagrange u v'
      rw [hnu_eq2, hv'_eq1] at hlag
      have hdet_sq : 1 ≤ (u.det v') ^ 2 := by
        have h1 : 1 ≤ |u.det v'| := by
          have := abs_pos.mpr hdet'; omega
        have : 1^2 ≤ |u.det v'|^2 := pow_le_pow_left₀ (by omega) h1 2
        rwa [sq_abs] at this
      have hdot_sq : (u.dot v') ^ 2 = 1 := by
        have hle1 : (u.dot v') ^ 2 ≤ 1 := by linarith
        by_contra hne
        have h0 : (u.dot v') ^ 2 = 0 := by have := sq_nonneg (u.dot v'); omega
        have hdet2 : (u.det v') ^ 2 = 2 := by linarith
        have hda : |u.det v'| ≤ 1 ∨ 2 ≤ |u.det v'| := by omega
        rcases hda with ha | ha
        · have : (u.det v') ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.det v')]
          omega
        · have : 4 ≤ (u.det v') ^ 2 := by rw [← sq_abs]; nlinarith
          omega
      have hdot_abs : |2 * u.dot v'| = 2 := by
        have h1 : u.dot v' = 1 ∨ u.dot v' = -1 := by
          have : (u.dot v' - 1) * (u.dot v' + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
        rcases h1 with h | h <;> rw [h] <;> decide
      -- Check q * (2*u.dot v') = 4 (not -4, since -4 gives v.norm = 5 < 6 = |2*u.dot v|!)
      have hnv_13 : v.norm = 13 := by
        change v.norm = q^2 * u.norm + v'.norm + q * (2 * u.dot v') at hexp
        change 2 * u.dot v = 2 * q * u.norm + 2 * u.dot v' at hdexp
        rcases hq_cases with h | h
        · rw [h, hnu_eq2] at hexp hdexp; rw [hv'_eq1] at hexp
          rcases (abs_eq (by omega : (0 : Int) ≤ 2)).mp hdot_abs with hd2 | hd2 <;> linarith
        · rw [h, hnu_eq2] at hexp hdexp; rw [hv'_eq1] at hexp
          rcases (abs_eq (by omega : (0 : Int) ≤ 2)).mp hdot_abs with hd2 | hd2 <;> linarith
      exact ⟨hnu2, h5u, by omega, by omega⟩
    · -- u.norm ≥ 4 (since u.norm ≠ 3!)
      have hnu4 : 4 ≤ u.norm := by have := norm_ne_three u; omega
      have hnv_ge : 4 * u.norm - v'.norm ≤ v.norm := by
        change v.norm = q^2 * u.norm + v'.norm + q * (2 * u.dot v') at hexp
        change 2 * u.dot v = 2 * q * u.norm + 2 * u.dot v' at hdexp
        rcases hq_cases with h | h
        · rw [h] at hexp hdexp; linarith
        · rw [h] at hexp hdexp; linarith
      by_cases hnu4_eq : u.norm = 4
      · have hv'_le2 : v'.norm ≤ 2 := by have := norm_ne_three v'; omega
        exact ⟨hnu2, h5u, by omega, by omega⟩
      · have hnu5 : 5 ≤ u.norm := by omega
        exact ⟨hnu2, h5u, by omega, by omega⟩

private lemma pellAB_step_ineqs {k : Nat} (hk : k ≤ 12) :
    (pellAB (k + 3)).1 ≤ 4 * (pellAB (k + 2)).1 + 11 * (pellAB (k + 1)).1 ∧
    (pellAB (k + 3)).2 ≤ 19 * (pellAB (k + 2)).1 + 55 * (pellAB (k + 1)).1 ∧
    (pellAB (k + 3)).1 ≤ 6 * (pellAB (k + 2)).1 + (pellAB (k + 1)).1 ∧
    (pellAB (k + 3)).2 ≤ 29 * (pellAB (k + 2)).1 + 5 * (pellAB (k + 1)).1 := by
  interval_cases k <;> decide

/-- Inductive Pell lower bound for `k + 1` nonterminal Gauss rounds (`k ≤ 12`) starting with `|2·u·v| ≤ v.norm`. -/
private lemma pell_ind {k : Nat} (hk : k ≤ 12) :
    ∀ {u v : Vec2},
      u.det v ≠ 0 → |2 * u.dot v| ≤ v.norm → u.norm < v.norm →
      NontermRounds (k + 1) u v →
      (pellAB (k + 1)).1 ≤ u.norm ∧
      (pellAB (k + 1)).2 ≤ 5 * u.norm - (gaussNext u v).norm ∧
      (pellAB (k + 2)).1 ≤ v.norm ∧
      (pellAB (k + 2)).2 ≤ 5 * v.norm - u.norm := by
  induction k with
  | zero =>
    intro u v hdet hd_nv hlt h1
    exact pell_base hdet hd_nv hlt h1
  | succ k ih =>
    intro u v hdet hd_nv hlt hrec
    obtain ⟨hnu_pos, hv'_lt, hrec'⟩ := hrec
    set q := roundAway (u.dot v) u.norm
    set v' := gaussNext u v
    have hdet' : v'.det u ≠ 0 := by
      dsimp only [v', gaussNext]; rw [Vec2.det_swap, Vec2.det_subMul]; exact neg_ne_zero.mpr hdet
    have hrem : |2 * u.dot v'| ≤ u.norm := by
      have h := roundAway_rem_bound (dot := u.dot v) hnu_pos
      have hd := Vec2.dot_subMul u v q
      dsimp only [v', gaussNext, q] at hd ⊢; rwa [hd]
    have hd'_u : |2 * v'.dot u| ≤ u.norm := by rw [Vec2.dot_comm]; exact hrem
    obtain ⟨hA1, hB1, hA2, hB2⟩ := ih (by omega) hdet' hd'_u hv'_lt hrec'
    have hq2 : 2 ≤ |q| := abs_q_ge_two hnu_pos (le_of_lt hlt) hd_nv hv'_lt
    have hexp : v.norm = q^2 * u.norm + v'.norm + q * (2 * u.dot v') := norm_subMul_expand u v q
    have hineqs := pellAB_step_ineqs (k := k) (by omega)
    -- Also unpack step k+1 from (v', u) to get q' and v'' = gaussNext v' u!
    obtain ⟨hv'_pos, hv''_lt, _⟩ := hrec'
    set q' := roundAway (v'.dot u) v'.norm
    set v'' := gaussNext v' u
    have hq'2 : 2 ≤ |q'| := abs_q_ge_two hv'_pos (le_of_lt hv'_lt) hd'_u hv''_lt
    -- Show (pellAB (k+3)).1 ≤ v.norm and (pellAB (k+3)).2 ≤ 5*v.norm - u.norm!
    have hstep_AB : (pellAB (k + 3)).1 ≤ v.norm ∧ (pellAB (k + 3)).2 ≤ 5 * v.norm - u.norm := by
      by_cases hq3 : 3 ≤ |q|
      · have hq_prod : -(|q| * u.norm) ≤ q * (2 * u.dot v') := by
          have : |q * (2 * u.dot v')| ≤ |q| * u.norm := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrem (abs_nonneg q)
          linarith [(abs_le.mp this).1]
        have hq_sq : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
        have hnv_ge : 6 * u.norm + v'.norm ≤ v.norm := by
          have h6 : 6 ≤ |q| ^ 2 - |q| := by nlinarith
          have : 6 * u.norm ≤ (|q| ^ 2 - |q|) * u.norm := by nlinarith
          nlinarith
        exact ⟨by linarith [hineqs.2.2.1], by linarith [hineqs.2.2.2]⟩
      · have hq_eq : |q| = 2 := by omega
        have hpos_prod : 0 < q * (2 * u.dot v') := by
          -- Reuse q2_pos_product logic directly with hv'_lt!
          have hq_cases : q = 2 ∨ q = -2 := by
            rcases (abs_eq (by omega : (0 : Int) ≤ 2)).mp hq_eq with h | h <;> [left; right] <;> exact h
          by_contra hle
          have hdexp : 2 * u.dot v = 2 * q * u.norm + 2 * u.dot v' := d2_expand u v q
          have hd_le := abs_le.mp hd_nv
          have hv'_red : |2 * v'.dot u| ≤ v'.norm := by
            rw [Vec2.dot_comm]
            rcases hq_cases with h | h
            · rw [h] at hexp hdexp hle
              rw [abs_of_nonpos (by linarith : 2 * u.dot v' ≤ 0)]; linarith
            · rw [h] at hexp hdexp hle
              rw [abs_of_nonneg (by linarith : 0 ≤ 2 * u.dot v')]; linarith
          have hnext_eq : v''.norm = u.norm - q' * (2 * v'.dot u - q' * v'.norm) :=
            Vec2.norm_subMul v' u q'
          have hv'_red2 := abs_le.mp hv'_red
          have hle0 : q' * (2 * v'.dot u - q' * v'.norm) ≤ 0 := by
            by_cases h0 : q' = 0
            · rw [h0]; norm_num
            · by_cases hp : 0 < q'
              · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by nlinarith)
              · have hqn : q' ≤ -1 := by omega
                exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by nlinarith)
          linarith
        have hnv_eq : v.norm = 4 * u.norm + v'.norm + 2 * |2 * u.dot v'| := by
          have h1 : q ^ 2 = 4 := by rw [← sq_abs, hq_eq]; norm_num
          have h2 : q * (2 * u.dot v') = 2 * |2 * u.dot v'| := by
            have := abs_of_pos hpos_prod
            rw [abs_mul, hq_eq] at this; linarith
          rw [h1, h2] at hexp; exact hexp
        by_cases hq'3 : 3 ≤ |q'|
        · -- |q'| ≥ 3 => |2*v'.dot u| ≥ 5*v'.norm => v.norm ≥ 4*u.norm + 11*v'.norm!
          have hrem' : |2 * v'.dot v''| ≤ v'.norm := by
            have h := roundAway_rem_bound (dot := v'.dot u) hv'_pos
            have hd := Vec2.dot_subMul v' u q'
            dsimp only [v'', gaussNext, q'] at hd ⊢; rwa [hd]
          have hd'exp : 2 * v'.dot u = 2 * q' * v'.norm + 2 * v'.dot v'' := d2_expand v' u q'
          have hd_ge5 : 5 * v'.norm ≤ |2 * u.dot v'| := by
            rw [Vec2.dot_comm]
            have h1 : |2 * q' * v'.norm| = 2 * |q'| * v'.norm := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2), abs_of_pos hv'_pos]
            have h2 := abs_sub_abs_le_abs_sub (2 * q' * v'.norm) (-(2 * v'.dot v''))
            have h3 : 2 * q' * v'.norm - -(2 * v'.dot v'') = 2 * v'.dot u := by linarith
            rw [h3, abs_neg, h1] at h2
            nlinarith
          have hnv_ge : 4 * u.norm + 11 * v'.norm ≤ v.norm := by linarith
          exact ⟨by linarith [hineqs.1], by linarith [hineqs.2.1]⟩
        · -- |q'| = 2 => v''.norm = u.norm + 4*v'.norm - 2*|2*v'.dot u| (exact identity!)
          have hq'_eq : |q'| = 2 := by omega
          have hq'_cases : q' = 2 ∨ q' = -2 := by
            rcases (abs_eq (by omega : (0 : Int) ≤ 2)).mp hq'_eq with h | h <;> [left; right] <;> exact h
          have hv''_eq : v''.norm = u.norm - q' * (2 * v'.dot u - q' * v'.norm) :=
            Vec2.norm_subMul v' u q'
          have h2d_ge : u.norm + 4 * v'.norm - v''.norm ≤ 2 * |2 * u.dot v'| := by
            rw [Vec2.dot_comm]
            rcases hq'_cases with h | h
            · rw [h] at hv''_eq
              have := le_abs_self (2 * v'.dot u); linarith
            · rw [h] at hv''_eq
              have := neg_le_abs (2 * v'.dot u); linarith
          have hnv_ge : 5 * u.norm + (5 * v'.norm - v''.norm) ≤ v.norm := by linarith
          have hdefA : (pellAB (k + 3)).1 = 5 * (pellAB (k + 2)).1 + (pellAB (k + 1)).2 := rfl
          have hdefB : (pellAB (k + 3)).2 = 5 * (pellAB (k + 3)).1 - (pellAB (k + 2)).1 := rfl
          exact ⟨by rw [hdefA]; linarith, by rw [hdefB, hdefA]; linarith⟩
    exact ⟨hA2, hB2, hstep_AB.1, hstep_AB.2⟩

/-- Sharp 14-round `ℤ²` Pell termination theorem: no eligible sorted basis (`u.norm ≤ v.norm < 2^35`,
`u.det v ≠ 0`) can perform 14 nonterminal Gauss reduction rounds! -/
theorem terminates_sorted_lt_14 {u v : Vec2}
    (hdet : u.det v ≠ 0) (hle : u.norm ≤ v.norm) (hnv_lt : v.norm < 2^35) :
    ¬ NontermRounds 14 u v := by
  intro h14
  obtain ⟨hnu_pos, hv'_lt, h13⟩ := h14
  set q0 := roundAway (u.dot v) u.norm
  set v' := gaussNext u v
  have hdet' : v'.det u ≠ 0 := by
    dsimp only [v', gaussNext]; rw [Vec2.det_swap, Vec2.det_subMul]; exact neg_ne_zero.mpr hdet
  have hrem0 : |2 * u.dot v'| ≤ u.norm := by
    have h := roundAway_rem_bound (dot := u.dot v) hnu_pos
    have hd := Vec2.dot_subMul u v q0
    dsimp only [v', gaussNext, q0] at hd ⊢; rwa [hd]
  have hd'_u : |2 * v'.dot u| ≤ u.norm := by rw [Vec2.dot_comm]; exact hrem0
  obtain ⟨hA13, hB13, hA14, _⟩ := pell_ind (k := 12) (by omega) hdet' hd'_u hv'_lt h13
  have hvA13 : (pellAB 13).1 = 3358915562 := by decide
  have hvB13 : (pellAB 13).2 = 16218279009 := by decide
  have hvA14 : (pellAB 14).1 = 19577194573 := by decide
  rw [hvA13] at hA13; rw [hvB13] at hB13; rw [hvA14] at hA14
  have hexp : v.norm = q0^2 * u.norm + v'.norm + q0 * (2 * u.dot v') := norm_subMul_expand u v q0
  have hq0_ne0 : q0 ≠ 0 := by
    intro h0
    have : v'.norm = v.norm := by
      dsimp only [v', gaussNext]; rw [Vec2.norm_subMul]
      change v.norm - q0 * (2 * u.dot v - q0 * u.norm) = v.norm; rw [h0]; ring
    omega
  by_cases hq0_2 : 2 ≤ |q0|
  · -- |q0| ≥ 2 => v.norm ≥ 2*u.norm ≥ 39,154,389,146 > 2^35!
    have hq_prod : -(|q0| * u.norm) ≤ q0 * (2 * u.dot v') := by
      have : |q0 * (2 * u.dot v')| ≤ |q0| * u.norm := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrem0 (abs_nonneg q0)
      linarith [(abs_le.mp this).1]
    have hq_sq : q0 ^ 2 = |q0| ^ 2 := (sq_abs q0).symm
    have h2u : 2 * u.norm ≤ v.norm := by
      have h2 : 2 ≤ |q0| ^ 2 - |q0| := by nlinarith
      have : 2 * u.norm ≤ (|q0| ^ 2 - |q0|) * u.norm := by nlinarith
      nlinarith [v'.norm_nonneg]
    omega
  · -- |q0| = 1: v.norm = u.norm + v'.norm + q0 * (2*u.dot v')
    have hq0_cases : q0 = 1 ∨ q0 = -1 := by
      have := abs_le.mp (show |q0| ≤ 1 by omega); omega
    obtain ⟨hv'_pos, hv''_lt, _⟩ := h13
    set q1 := roundAway (v'.dot u) v'.norm
    set v'' := gaussNext v' u
    have hq1_2 : 2 ≤ |q1| := abs_q_ge_two hv'_pos (le_of_lt hv'_lt) hd'_u hv''_lt
    -- Show |2*u.dot v'| > 3*v'.norm (since |q1| ≥ 2), so q0*(2*u.dot v') > 0 (else v.norm < u.norm)!
    have hrem1 : |2 * v'.dot v''| ≤ v'.norm := by
      have h := roundAway_rem_bound (dot := v'.dot u) hv'_pos
      have hd := Vec2.dot_subMul v' u q1
      dsimp only [v'', gaussNext, q1] at hd ⊢; rwa [hd]
    have hd1_exp : 2 * v'.dot u = 2 * q1 * v'.norm + 2 * v'.dot v'' := d2_expand v' u q1
    have hd1_ge : (2 * |q1| - 1) * v'.norm ≤ |2 * u.dot v'| := by
      rw [Vec2.dot_comm]
      have h1 : |2 * q1 * v'.norm| = 2 * |q1| * v'.norm := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2), abs_of_pos hv'_pos]
      have h2 := abs_sub_abs_le_abs_sub (2 * q1 * v'.norm) (-(2 * v'.dot v''))
      have h3 : 2 * q1 * v'.norm - -(2 * v'.dot v'') = 2 * v'.dot u := by linarith
      rw [h3, abs_neg, h1] at h2
      nlinarith
    have hd1_gt_v' : v'.norm < |2 * u.dot v'| := by nlinarith
    have hnv_eq : v.norm = u.norm + v'.norm + |2 * u.dot v'| := by
      rcases hq0_cases with h | h
      · rw [h] at hexp
        by_cases hp : 0 ≤ 2 * u.dot v'
        · rw [abs_of_nonneg hp]; linarith
        · rw [abs_of_neg (by omega)] at hd1_gt_v'; linarith
      · rw [h] at hexp
        by_cases hp : 0 ≤ 2 * u.dot v'
        · rw [abs_of_nonneg hp] at hd1_gt_v'; linarith
        · rw [abs_of_neg (by omega)]; linarith
    by_cases hq1_3 : 3 ≤ |q1|
    · have : 5 * v'.norm ≤ |2 * u.dot v'| := by nlinarith
      omega
    · have hq1_eq : |q1| = 2 := by omega
      have hq1_cases : q1 = 2 ∨ q1 = -2 := by
        rcases (abs_eq (by omega : (0 : Int) ≤ 2)).mp hq1_eq with h | h <;> [left; right] <;> exact h
      have hv''_eq : v''.norm = u.norm - q1 * (2 * v'.dot u - q1 * v'.norm) :=
        Vec2.norm_subMul v' u q1
      have h2d_ge : u.norm + 4 * v'.norm - v''.norm ≤ 2 * |2 * u.dot v'| := by
        rw [Vec2.dot_comm]
        rcases hq1_cases with h | h
        · rw [h] at hv''_eq; have := le_abs_self (2 * v'.dot u); linarith
        · rw [h] at hv''_eq; have := neg_le_abs (2 * v'.dot u); linarith
      omega

end HermiteSVP.PingPong54
