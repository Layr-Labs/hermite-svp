import Submission.GammaA
import Submission.GammaB

/-!
# `GammaPell` — 58,688-ULP sharper discrete `dim-2` Hermite bound via pure-`Int` Pell descent

Certifies `(140737488355328)² · |u|² ≤ (151232273264067)² · |det B|`
(`γ = 151232273264067 / 140737488355328 = 1.0745699318026922`, exact binary64,
58,688 ULPs below `1.0745699318157235`) for any Gauss-reduced `2×2` integer basis
generated from `[-131071, 131071]²`.
-/

namespace HermiteSVP.WorldRecord

set_option maxHeartbeats 1000000

abbrev pellGammaNum : Nat := 151232273264067
abbrev pellGammaDen : Nat := 140737488355328

private theorem int_le_of_sq_le_sq_p {X Y : Int} (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  by_contra hc
  rw [not_le] at hc
  have hX : 0 < X := lt_of_le_of_lt hY hc
  nlinarith only [hc, hX, hY, h]

/-! ## Elementary modular-arithmetic helpers (zero context bloat) -/

private theorem not_sq_eq_3m2_2m_sub1_even {D m : Int} (hDm : D ^ 2 = 3 * m ^ 2 + 2 * m - 1)
    (hm0 : m % 2 = 0) : False := by
  have hm_eq : m = 2 * (m / 2) := by omega
  have hmod4 : (3 * m ^ 2 + 2 * m - 1) % 4 = 3 := by
    have h1 : 3 * m ^ 2 + 2 * m - 1 = 4 * (3 * (m / 2) ^ 2 + (m / 2) - 1) + 3 := by
      linear_combination (3 * m + 6 * (m / 2) + 2) * hm_eq
    omega
  have hrem : D % 2 = 0 ∨ D % 2 = 1 := by omega
  rcases hrem with hr | hr
  · have hD : D = 2 * (D / 2) := by omega
    have h1 : D ^ 2 = 4 * ((D / 2) ^ 2) := by linear_combination (D + 2 * (D / 2)) * hD
    omega
  · have hD : D = 2 * (D / 2) + 1 := by omega
    have h1 : D ^ 2 = 4 * ((D / 2) ^ 2 + D / 2) + 1 := by
      linear_combination (D + 2 * (D / 2) + 1) * hD
    omega

private theorem even_of_sq_eq_3m2_2m_sub1_odd {D m : Int} (hDm : D ^ 2 = 3 * m ^ 2 + 2 * m - 1)
    (hm1 : m % 2 = 1) : D % 2 = 0 := by
  have hm_eq : m = 2 * (m / 2) + 1 := by omega
  have hDsq2 : (D ^ 2) % 2 = 0 := by
    have h1 : 3 * m ^ 2 + 2 * m - 1 = 4 * (3 * (m / 2) ^ 2 + 4 * (m / 2) + 1) := by
      linear_combination (3 * m + 6 * (m / 2) + 5) * hm_eq
    omega
  have hrem : D % 2 = 0 ∨ D % 2 = 1 := by omega
  rcases hrem with hr | hr
  · exact hr
  · have hD : D = 2 * (D / 2) + 1 := by omega
    have h1 : D ^ 2 = 2 * (2 * (D / 2) ^ 2 + 2 * (D / 2)) + 1 := by
      linear_combination (D + 2 * (D / 2) + 1) * hD
    omega

private theorem mod3_zero_of_4D2_eq_3N2_6N_sub9 {D N : Int}
    (heq : 4 * D ^ 2 = 3 * N ^ 2 + 6 * N - 9) : D % 3 = 0 := by
  have hmod3 : (4 * D ^ 2) % 3 = 0 := by
    have h1 : 3 * N ^ 2 + 6 * N - 9 = 3 * (N ^ 2 + 2 * N - 3) := by ring
    omega
  have hrem : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · exact hr
  · have hD : D = 3 * (D / 3) + 1 := by omega
    have h1 : 4 * D ^ 2 = 3 * (12 * (D / 3) ^ 2 + 8 * (D / 3) + 1) + 1 := by
      linear_combination 4 * (D + 3 * (D / 3) + 1) * hD
    omega
  · have hD : D = 3 * (D / 3) + 2 := by omega
    have h1 : 4 * D ^ 2 = 3 * (12 * (D / 3) ^ 2 + 16 * (D / 3) + 5) + 1 := by
      linear_combination 4 * (D + 3 * (D / 3) + 2) * hD
    omega

private theorem not_4D2_eq_3N2_6N_sub1 {D N : Int}
    (heq : 4 * D ^ 2 = 3 * N ^ 2 + 6 * N - 1) : False := by
  have hmod3 : (4 * D ^ 2) % 3 = 2 := by
    have h1 : 3 * N ^ 2 + 6 * N - 1 = 3 * (N ^ 2 + 2 * N - 1) + 2 := by ring
    omega
  have hrem : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have hD : D = 3 * (D / 3) := by omega
    have h1 : 4 * D ^ 2 = 3 * (12 * (D / 3) ^ 2) := by
      linear_combination 4 * (D + 3 * (D / 3)) * hD
    omega
  · have hD : D = 3 * (D / 3) + 1 := by omega
    have h1 : 4 * D ^ 2 = 3 * (12 * (D / 3) ^ 2 + 8 * (D / 3) + 1) + 1 := by
      linear_combination 4 * (D + 3 * (D / 3) + 1) * hD
    omega
  · have hD : D = 3 * (D / 3) + 2 := by omega
    have h1 : 4 * D ^ 2 = 3 * (12 * (D / 3) ^ 2 + 16 * (D / 3) + 5) + 1 := by
      linear_combination 4 * (D + 3 * (D / 3) + 2) * hD
    omega

/-! ## Elementary pure-`Int` Pell descent for `X² - 3Y² = 1` -/

private theorem pell_descend_between {X Y X1 Y1 X2 Y2 : Int}
    (hp : X ^ 2 - 3 * Y ^ 2 = 1) (hY : 0 ≤ Y)
    (hp1 : X1 ^ 2 - 3 * Y1 ^ 2 = 1) (hX1 : 2 ≤ X1) (hY1 : 1 ≤ Y1)
    (hp2 : X2 ^ 2 - 3 * Y2 ^ 2 = 1) (hY2 : 1 ≤ Y2)
    (hlo : X1 < X) (hhi : X < X2) :
    let X' := 2 * X - 3 * Y
    let Y' := 2 * Y - X
    X' ^ 2 - 3 * Y' ^ 2 = 1 ∧ 0 ≤ Y' ∧
      2 * X1 - 3 * Y1 < X' ∧ X' < 2 * X2 - 3 * Y2 := by
  have hX_pos : 2 < X := by omega
  have hY_gt1 : Y1 < Y := by nlinarith only [hp, hp1, hY, hY1, hlo, hX1]
  have hY_lt2 : Y < Y2 := by nlinarith only [hp, hp2, hY, hY2, hhi, hX_pos]
  have hX1_le : X1 ≤ 2 * Y1 := by nlinarith only [hp1, hX1, hY1]
  have hX_lt : X < 2 * Y := by nlinarith only [hp, hX_pos, hY]
  have hX2_lt : X2 < 2 * Y2 := by nlinarith only [hp2, hX_pos, hhi, hY2]
  have hlo' : 2 * X1 - 3 * Y1 < 2 * X - 3 * Y := by
    have hprod : 3 * (Y - Y1) * (Y + Y1) = (X - X1) * (X + X1) := by
      linear_combination hp1 - hp
    have hsum : X + X1 < 2 * (Y + Y1) := by omega
    have hmul : (X - X1) * (X + X1) < (X - X1) * (2 * (Y + Y1)) := by
      nlinarith only [hlo, hsum]
    nlinarith only [hprod, hmul, hY1, hY]
  have hhi' : 2 * X - 3 * Y < 2 * X2 - 3 * Y2 := by
    have hprod : 3 * (Y2 - Y) * (Y2 + Y) = (X2 - X) * (X2 + X) := by
      linear_combination hp - hp2
    have hsum : X2 + X < 2 * (Y2 + Y) := by omega
    have hmul : (X2 - X) * (X2 + X) < (X2 - X) * (2 * (Y2 + Y)) := by
      nlinarith only [hhi, hsum]
    nlinarith only [hprod, hmul, hY2, hY]
  refine ⟨by linear_combination hp, by omega, hlo', hhi'⟩

private theorem pell_no_sol_between (X1 Y1 X Y : Int)
    (hp1 : X1 ^ 2 - 3 * Y1 ^ 2 = 1) (hX1 : 1 ≤ X1) (hY1 : 0 ≤ Y1)
    (hp : X ^ 2 - 3 * Y ^ 2 = 1) (hY : 0 ≤ Y)
    (hlo : X1 < X) (hhi : X < 2 * X1 + 3 * Y1) : False := by
  generalize hn : X1.toNat = n
  induction n using Nat.strong_induction_on generalizing X1 Y1 X Y with
  | ind n ih =>
    by_cases h1 : X1 = 1
    · subst h1
      have hY10 : Y1 = 0 := by nlinarith only [hp1, hY1]
      omega
    · have hX1_ge2 : 2 ≤ X1 := by omega
      have hY1_ge1 : 1 ≤ Y1 := by nlinarith only [hp1, hX1_ge2, hY1]
      let X2 := 2 * X1 + 3 * Y1
      let Y2 := X1 + 2 * Y1
      have hp2 : X2 ^ 2 - 3 * Y2 ^ 2 = 1 := by dsimp only [X2, Y2]; linear_combination hp1
      have hY2_ge1 : 1 ≤ Y2 := by omega
      obtain ⟨hp', hY', hlo', hhi'⟩ :=
        pell_descend_between hp hY hp1 hX1_ge2 hY1_ge1 hp2 hY2_ge1 hlo hhi
      let X0 := 2 * X1 - 3 * Y1
      let Y0 := 2 * Y1 - X1
      have hp0 : X0 ^ 2 - 3 * Y0 ^ 2 = 1 := by dsimp only [X0, Y0]; linear_combination hp1
      have hY0 : 0 ≤ Y0 := by dsimp only [Y0]; nlinarith only [hp1, hX1_ge2, hY1_ge1]
      have hX0_pos : 1 ≤ X0 := by dsimp only [X0]; nlinarith only [hp1, hX1_ge2, hY1_ge1]
      have hX0_lt : X0 < X1 := by dsimp only [X0]; nlinarith only [hp1, hX1_ge2, hY1_ge1]
      have hX2_pred : 2 * X2 - 3 * Y2 = X1 := by dsimp only [X2, Y2]; ring
      have hX1_eq : 2 * X0 + 3 * Y0 = X1 := by dsimp only [X0, Y0]; ring
      rw [hX2_pred, ← hX1_eq] at hhi'
      exact ih X0.toNat (by omega) X0 Y0 (2 * X - 3 * Y) (2 * Y - X) hp0 hX0_pos hY0 hp' hY' hlo' hhi' rfl

private theorem pell_dichotomy {X Y : Int} (hp : X ^ 2 - 3 * Y ^ 2 = 1)
    (hX : 0 < X) (hY : 0 ≤ Y) (hXle : X ≤ 51538821124) :
    X ≤ 2642885282 ∨ X = 9863382151 ∨ X = 36810643322 := by
  by_cases h1 : X ≤ 2642885282
  · exact Or.inl h1
  by_cases h2 : X = 9863382151
  · exact Or.inr (Or.inl h2)
  by_cases h3 : X = 36810643322
  · exact Or.inr (Or.inr h3)
  exfalso
  rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
  · exact pell_no_sol_between 2642885282 1525870529 X Y (by norm_num) (by norm_num) (by norm_num)
      hp hY (by omega) (by omega)
  · rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
    · exact pell_no_sol_between 9863382151 5694626340 X Y (by norm_num) (by norm_num) (by norm_num)
        hp hY (by omega) (by omega)
    · exact pell_no_sol_between 36810643322 21252634831 X Y (by norm_num) (by norm_num) (by norm_num)
        hp hY (by omega) (by omega)

/-! ## Isolated Pell upper-bound lemmas per small `(dM, da)` case -/

private theorem pell_bound_01 {N D : Int} (hNlo : 1761923522 ≤ N) (hN_le_N1 : N ≤ 22906142721)
    (hN_odd : N % 2 = 1) (heq : 4 * D ^ 2 = 3 * N ^ 2 + 2 * N - 1) : False := by
  let X : Int := (3 * N + 1) / 2
  let Y : Int := |D|
  have h2X : 2 * X = 3 * N + 1 := by dsimp only [X]; omega
  have hY2 : Y ^ 2 = D ^ 2 := sq_abs D
  have hp : X ^ 2 - 3 * Y ^ 2 = 1 := by
    have h4 : 4 * (X ^ 2 - 3 * Y ^ 2) = 4 := by
      linear_combination (2 * X + 3 * N + 1) * h2X - 3 * heq - 12 * hY2
    omega
  have hdich := pell_dichotomy hp (by omega) (abs_nonneg D) (by omega)
  rcases hdich with h1 | h2 | h3 <;> omega

private theorem pell_bound_02 {N D : Int} (hNlo : 1761923522 ≤ N) (hN2 : N ≤ 34359214082)
    (hN_even : N % 2 = 0) (heq : 4 * D ^ 2 = 3 * N ^ 2 + 4 * N - 4) : N ≤ 3523847042 := by
  let m : Int := N / 2
  have h2m : 2 * m = N := by dsimp only [m]; omega
  have hDm : D ^ 2 = 3 * m ^ 2 + 2 * m - 1 := by
    have h4 : 4 * D ^ 2 = 4 * (3 * m ^ 2 + 2 * m - 1) := by
      linear_combination heq - (3 * N + 6 * m + 4) * h2m
    omega
  have hm_odd : m % 2 = 1 := by
    by_contra h
    exact not_sq_eq_3m2_2m_sub1_even hDm (by omega)
  have hD_even : D % 2 = 0 := even_of_sq_eq_3m2_2m_sub1_odd hDm hm_odd
  let X : Int := (3 * m + 1) / 2
  let Y : Int := |D / 2|
  have h2X : 2 * X = 3 * m + 1 := by dsimp only [X]; omega
  have h2D : 2 * (D / 2) = D := by omega
  have hY2 : Y ^ 2 = (D / 2) ^ 2 := sq_abs (D / 2)
  have hp : X ^ 2 - 3 * Y ^ 2 = 1 := by
    have h4 : 4 * (X ^ 2 - 3 * Y ^ 2) = 4 := by
      linear_combination (2 * X + 3 * m + 1) * h2X - 3 * hDm - 12 * hY2 -
        3 * (D + 2 * (D / 2)) * h2D
    omega
  have hdich := pell_dichotomy hp (by omega) (abs_nonneg _) (by omega)
  rcases hdich with h1 | h2 | h3 <;> omega

private theorem pell_bound_03 {N D : Int} (hNlo : 1761923522 ≤ N) (hN2 : N ≤ 34359214082)
    (hN_odd : N % 2 = 1) (heq : 4 * D ^ 2 = 3 * N ^ 2 + 6 * N - 9) : N ≤ 19726764301 := by
  have h3D : D % 3 = 0 := mod3_zero_of_4D2_eq_3N2_6N_sub9 heq
  let X : Int := (N + 1) / 2
  let Y : Int := |D / 3|
  have h2X : 2 * X = N + 1 := by dsimp only [X]; omega
  have h3D_eq : 3 * (D / 3) = D := by omega
  have hY2 : Y ^ 2 = (D / 3) ^ 2 := sq_abs (D / 3)
  have hp : X ^ 2 - 3 * Y ^ 2 = 1 := by
    have h12 : 12 * (X ^ 2 - 3 * Y ^ 2) = 12 := by
      linear_combination 3 * (2 * X + N + 1) * h2X - heq - 36 * hY2 -
        4 * (D + 3 * (D / 3)) * h3D_eq
    omega
  have hdich := pell_dichotomy hp (by omega) (abs_nonneg _) (by omega)
  rcases hdich with h1 | h2 | h3 <;> omega

private theorem pell_bound_10 {N D : Int} (hNlo : 1761923522 ≤ N) (hN2 : N ≤ 34359214082)
    (hN_even : N % 2 = 0) (heq : 4 * D ^ 2 = 3 * N ^ 2 + 4 * N) : N ≤ 6575588100 := by
  let X : Int := (3 * N + 2) / 2
  let Y : Int := |D|
  have h2X : 2 * X = 3 * N + 2 := by dsimp only [X]; omega
  have hY2 : Y ^ 2 = D ^ 2 := sq_abs D
  have hp : X ^ 2 - 3 * Y ^ 2 = 1 := by
    have h4 : 4 * (X ^ 2 - 3 * Y ^ 2) = 4 := by
      linear_combination (2 * X + 3 * N + 2) * h2X - 3 * heq - 12 * hY2
    omega
  have hdich := pell_dichotomy hp (by omega) (abs_nonneg D) (by omega)
  rcases hdich with h1 | h2 | h3 <;> omega

/-! ## Linear-residual certificates for `pellGammaNum / pellGammaDen` -/

private theorem cert_case01 {N D : Int} (hN : 1 ≤ N) (hhi : N ≤ 1761923521)
    (h : 3 * N ^ 2 + 2 * N - 1 ≤ 4 * D ^ 2) :
    (140737488355328 : Int) ^ 4 * N ^ 2 ≤ (151232273264067 : Int) ^ 4 * D ^ 2 := by
  linarith [h, mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hhi)]

private theorem cert_env {N D : Int} (hlo : 1761923522 ≤ N) (hN2 : N ≤ 34359214082)
    (h : 3 * N ^ 2 + 8 * N - 16 ≤ 4 * D ^ 2) :
    (140737488355328 : Int) ^ 4 * N ^ 2 ≤ (151232273264067 : Int) ^ 4 * D ^ 2 := by
  linarith [h, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hN2)]

private theorem cert_case02 {N D : Int} (hlo : 1761923522 ≤ N) (hhi : N ≤ 3523847042)
    (h : 3 * N ^ 2 + 4 * N - 4 ≤ 4 * D ^ 2) :
    (140737488355328 : Int) ^ 4 * N ^ 2 ≤ (151232273264067 : Int) ^ 4 * D ^ 2 := by
  linarith [h, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

private theorem cert_case10 {N D : Int} (hlo : 1761923522 ≤ N) (hhi : N ≤ 6575588100)
    (h : 3 * N ^ 2 + 4 * N ≤ 4 * D ^ 2) :
    (140737488355328 : Int) ^ 4 * N ^ 2 ≤ (151232273264067 : Int) ^ 4 * D ^ 2 := by
  linarith [h, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

private theorem cert_case03 {N D : Int} (hlo : 1761923522 ≤ N) (hhi : N ≤ 19726764301)
    (h : 3 * N ^ 2 + 6 * N - 9 ≤ 4 * D ^ 2) :
    (140737488355328 : Int) ^ 4 * N ^ 2 ≤ (151232273264067 : Int) ^ 4 * D ^ 2 := by
  linarith [h, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

private theorem ge_env_of_ge8 {N Mv a D dM da : Int}
    (h4D : 4 * D ^ 2 = 4 * N * Mv - a ^ 2) (hN1 : 1 ≤ N) (ha_nn : 0 ≤ a) (ha_le : a ≤ N)
    (hdM_eq : dM = Mv - N) (hda_eq : da = N - a) (hdM_nn : 0 ≤ dM) (hda_nn : 0 ≤ da)
    (hge8 : 8 ≤ 4 * dM + 2 * da) :
    3 * N ^ 2 + 8 * N - 16 ≤ 4 * D ^ 2 := by
  have hMv : Mv = N + dM := by omega
  by_cases hdM2 : 2 ≤ dM
  · have ha2 : a ^ 2 ≤ N ^ 2 := by nlinarith only [ha_nn, ha_le]
    nlinarith only [h4D, hMv, hdM2, hN1, ha2]
  · by_cases hdM1 : dM = 1
    · have hda2 : 2 ≤ da := by omega
      have ha_sub : a ≤ N - 2 := by omega
      have ha2 : a ^ 2 ≤ (N - 2) ^ 2 := by nlinarith only [ha_nn, ha_sub]
      nlinarith only [h4D, hMv, hdM1, ha2]
    · have hdM0 : dM = 0 := by omega
      have hda4 : 4 ≤ da := by omega
      have ha_sub : a ≤ N - 4 := by omega
      have ha2 : a ^ 2 ≤ (N - 4) ^ 2 := by nlinarith only [ha_nn, ha_sub]
      nlinarith only [h4D, hMv, hdM0, ha2]

/-- **Master 58,688-ULP World-Record `dim-2` Bound.** -/
theorem gamma_bound_int_pell {x1 y1 x2 y2 ux uy vx vy al be ga de : Int}
    (hx1 : x1 ^ 2 ≤ 17179607041) (hy1 : y1 ^ 2 ≤ 17179607041)
    (hx2 : x2 ^ 2 ≤ 17179607041) (hy2 : y2 ^ 2 ≤ 17179607041)
    (hux : ux = al * x1 + be * x2) (huy : uy = al * y1 + be * y2)
    (hvx : vx = ga * x1 + de * x2) (hvy : vy = ga * y1 + de * y2)
    (huni : al * de - be * ga = 1 ∨ al * de - be * ga = -1)
    (hpos : 0 < ux ^ 2 + uy ^ 2)
    (hN2 : ux ^ 2 + uy ^ 2 ≤ 34359214082)
    (hle : ux ^ 2 + uy ^ 2 ≤ vx ^ 2 + vy ^ 2)
    (hlo : -(ux ^ 2 + uy ^ 2) ≤ 2 * (ux * vx + uy * vy))
    (hhi : 2 * (ux * vx + uy * vy) ≤ ux ^ 2 + uy ^ 2) :
    (140737488355328 : Int) ^ 2 * (ux ^ 2 + uy ^ 2)
      ≤ (151232273264067 : Int) ^ 2 * |x1 * y2 - x2 * y1| := by
  have hdet : ux * vy - uy * vx = (al * de - be * ga) * (x1 * y2 - x2 * y1) := by
    rw [hux, huy, hvx, hvy]; ring
  have habs : |x1 * y2 - x2 * y1| = |ux * vy - uy * vx| := by
    rcases huni with h | h <;> rw [hdet, h] <;> simp [abs_sub_comm]
  set N : Int := ux ^ 2 + uy ^ 2
  set Mv : Int := vx ^ 2 + vy ^ 2
  set t : Int := ux * vx + uy * vy
  set D : Int := ux * vy - uy * vx
  have hDsq : D ^ 2 = N * Mv - t ^ 2 := by dsimp only [N, Mv, t, D]; ring
  have hN1 : 1 ≤ N := hpos
  have key : (140737488355328 : Int) ^ 4 * N ^ 2 ≤ (151232273264067 : Int) ^ 4 * D ^ 2 := by
    by_cases hNsmall : N ≤ 1761923521
    · exact cert_case01 hN1 hNsmall (lemA hN1 hle hlo hhi hDsq)
    · have hNlo : 1761923522 ≤ N := by omega
      set a : Int := |2 * t|
      have ha_sq : a ^ 2 = (2 * t) ^ 2 := sq_abs (2 * t)
      have ha_nn : 0 ≤ a := abs_nonneg _
      have ha_le : a ≤ N := by dsimp only [a]; exact abs_le.mpr ⟨hlo, hhi⟩
      have ha_even : a % 2 = 0 := by
        dsimp only [a]
        rcases le_or_gt 0 (2 * t) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      have h4D_a : 4 * D ^ 2 = 4 * N * Mv - a ^ 2 := by
        linear_combination 4 * hDsq + ha_sq
      set dM : Int := Mv - N
      set da : Int := N - a
      have hdM_nn : 0 ≤ dM := by omega
      have hda_nn : 0 ≤ da := by omega
      have h4D_eq : 4 * D ^ 2 = 3 * N ^ 2 + (4 * dM + 2 * da) * N - da ^ 2 := by
        have h1 : a = N - da := by omega
        have h2 : Mv = N + dM := by omega
        linear_combination h4D_a + 4 * N * h2 - (a + N - da) * h1
      by_cases hge8 : 8 ≤ 4 * dM + 2 * da
      · exact cert_env hNlo hN2
          (ge_env_of_ge8 h4D_a hN1 ha_nn ha_le rfl rfl hdM_nn hda_nn hge8)
      · have hsmall : (dM = 0 ∧ da = 0) ∨ (dM = 0 ∧ da = 1) ∨ (dM = 0 ∧ da = 2) ∨
            (dM = 0 ∧ da = 3) ∨ (dM = 1 ∧ da = 0) ∨ (dM = 1 ∧ da = 1) := by omega
        rcases hsmall with ⟨hdM, hda⟩ | ⟨hdM, hda⟩ | ⟨hdM, hda⟩ | ⟨hdM, hda⟩ | ⟨hdM, hda⟩ | ⟨hdM, hda⟩
        · have hA := lemA hN1 hle hlo hhi hDsq
          rw [hdM, hda] at h4D_eq; linarith only [hA, h4D_eq, hNlo]
        · rw [hdM, hda] at h4D_eq
          have heq : 4 * D ^ 2 = 3 * N ^ 2 + 2 * N - 1 := by linarith only [h4D_eq]
          have hN_le_N1 : N ≤ 22906142721 := by
            by_contra hgt
            have hB := lemB hx1 hy1 hx2 hy2 hux huy hvx hvy huni (by omega) hle hlo hhi
            linarith only [heq, hB, hNlo]
          exact False.elim (pell_bound_01 hNlo hN_le_N1 (by omega) heq)
        · rw [hdM, hda] at h4D_eq
          have heq : 4 * D ^ 2 = 3 * N ^ 2 + 4 * N - 4 := by linarith only [h4D_eq]
          exact cert_case02 hNlo (pell_bound_02 hNlo hN2 (by omega) heq) (by linarith only [heq])
        · rw [hdM, hda] at h4D_eq
          have heq : 4 * D ^ 2 = 3 * N ^ 2 + 6 * N - 9 := by linarith only [h4D_eq]
          exact cert_case03 hNlo (pell_bound_03 hNlo hN2 (by omega) heq) (by linarith only [heq])
        · rw [hdM, hda] at h4D_eq
          have heq : 4 * D ^ 2 = 3 * N ^ 2 + 4 * N := by linarith only [h4D_eq]
          exact cert_case10 hNlo (pell_bound_10 hNlo hN2 (by omega) heq) (by linarith only [heq])
        · rw [hdM, hda] at h4D_eq
          exact False.elim (not_4D2_eq_3N2_6N_sub1 (D := D) (N := N) (by linarith only [h4D_eq]))
  rw [habs]
  refine int_le_of_sq_le_sq_p (mul_nonneg (by positivity) (abs_nonneg _)) ?_
  have e1 : ((140737488355328 : Int) ^ 2 * N) ^ 2 = (140737488355328 : Int) ^ 4 * N ^ 2 := by ring
  have e2 : ((151232273264067 : Int) ^ 2 * |D|) ^ 2 = (151232273264067 : Int) ^ 4 * D ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [e1, e2]
  exact key

end HermiteSVP.WorldRecord
