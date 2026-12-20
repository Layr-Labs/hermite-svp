import Submission.Gauss

namespace HermiteSVP.Fast244

open HermiteSVP.Gauss35

/-- Unconstrained 3-term linear potential on `(u, v)` (`u` shorter, `v` longer, `|2*u·v| ≤ v.norm`). -/
def phi (u v : Vec2) : Int := 25 * v.norm + 4 * u.norm - 2 * |2 * u.dot v|

def R : ℚ := 113 / 100
def baseR : ℚ := 50 / (R ^ 5)

lemma R_pos : (0 : ℚ) < R := by unfold R; norm_num
lemma R_ge_one : (1 : ℚ) ≤ R := by unfold R; norm_num
lemma baseR_pos : (0 : ℚ) < baseR := by unfold baseR R; norm_num

/-- Exact unsigned positive rounding `((d2 + nu) / 2) / nu` for `d2 ≥ 0, nu > 0`. -/
def roundPos (d2 nu : Int) : Int := ((d2 + nu) / 2) / nu

theorem roundPos_rem_bound {d2 nu : Int} (hd2 : 0 ≤ d2) (heven : 2 ∣ d2) (hnu : 0 < nu) :
    |d2 - 2 * roundPos d2 nu * nu| ≤ nu := by
  obtain ⟨dot, rfl⟩ := heven
  unfold roundPos
  have h1 : (2 * dot + nu) / 2 = dot + nu / 2 := by omega
  rw [h1]
  set q := (dot + nu / 2) / nu
  set r := (dot + nu / 2) % nu
  have hdiv : nu * q + r = dot + nu / 2 := Int.mul_ediv_add_emod (dot + nu / 2) nu
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < nu := Int.emod_lt_of_pos _ hnu
  have hq_comm : 2 * q * nu = 2 * (nu * q) := by ring
  rw [hq_comm, abs_le]
  constructor <;> omega

theorem roundPos_ge {d2 nu k : Int} (hd2 : (2 * k - 1) * nu ≤ d2) (heven : 2 ∣ d2) (hnu : 0 < nu) :
    k ≤ roundPos d2 nu := by
  obtain ⟨dot, rfl⟩ := heven
  unfold roundPos
  have h1 : (2 * dot + nu) / 2 = dot + nu / 2 := by omega
  rw [h1]
  have h2 : k * nu ≤ dot + nu / 2 := by nlinarith [show 2 * (nu / 2) ≥ nu - 1 by omega]
  have hdiv := Int.mul_ediv_add_emod (dot + nu / 2) nu
  have hr1 : (dot + nu / 2) % nu < nu := Int.emod_lt_of_pos _ hnu
  nlinarith

/-- Pure algebraic reduction identity for `v' = v - q * u` when `d2 = 2 * u.dot v`. -/
theorem norm_subMul_d2 (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - q * (2 * u.dot v - q * u.norm) :=
  Vec2.norm_subMul u v q

theorem norm_subMul_pos (u v : Vec2) (q : Int) :
    (v.subMul (-q) u).norm = v.norm - q * (-(2 * u.dot v) - q * u.norm) := by
  rw [Vec2.norm_subMul]; ring

theorem d2_subMul (u v : Vec2) (q : Int) :
    2 * u.dot (v.subMul q u) = 2 * u.dot v - 2 * q * u.norm := by
  rw [Vec2.dot_subMul]; ring

/-- Early exit theorem: if `1 ≤ u.norm < v.norm` and `|2 * u.dot v| ≤ v.norm` and `|2 * u.dot v| ≤ 3 * u.norm`,
then there exists `v'` with `u.det v' = u.det v`, `u.norm ≤ v'.norm`, and `|2 * u.dot v'| ≤ u.norm`. -/
theorem early_exit_reduced (u v : Vec2)
    (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hd2_nv : |2 * u.dot v| ≤ v.norm) (hd2_3 : |2 * u.dot v| ≤ 3 * u.norm) :
    ∃ v', u.det v' = u.det v ∧ u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm := by
  by_cases h1 : |2 * u.dot v| ≤ u.norm
  · exact ⟨v, rfl, le_of_lt hlt, h1⟩
  · by_cases hpos : 0 ≤ 2 * u.dot v
    · rw [abs_of_nonneg hpos] at hd2_nv h1 hd2_3
      refine ⟨v.subMul 1 u, Vec2.det_subMul u v 1, ?_, ?_⟩
      · rw [Vec2.norm_subMul]; linarith
      · rw [d2_subMul, abs_le]; constructor <;> linarith
    · rw [abs_of_neg (by omega)] at hd2_nv h1 hd2_3
      refine ⟨v.subMul (-1) u, Vec2.det_subMul u v (-1), ?_, ?_⟩
      · rw [Vec2.norm_subMul]; linarith
      · rw [d2_subMul, abs_le]; constructor <;> linarith

/-- Sign-preservation exit for `q = ±2`: if `|2*u·v| ≤ v.norm`, `v' = v - (±2)*u`,
`v'.norm < u.norm`, and `(±1)*(2*u·v') ≤ 0`, then `|2*u·v'| ≤ v'.norm`, so `v'` is Gauss-reduced! -/
theorem q2_sign_exit (u v : Vec2) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1)
    (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hd2_gt : 3 * u.norm < sgn * (2 * u.dot v))
    (hd2'_le0 : sgn * (2 * u.dot (v.subMul (sgn * 2) u)) ≤ 0) :
    |2 * u.dot (v.subMul (sgn * 2) u)| ≤ (v.subMul (sgn * 2) u).norm := by
  set v' := v.subMul (sgn * 2) u
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hnu : 0 ≤ u.norm := u.norm_nonneg
  have hd2_id : sgn * (2 * u.dot v) = 4 * u.norm + sgn * (2 * u.dot v') := by
    dsimp only [v']; rw [d2_subMul]; nlinarith
  have hnv_id : v.norm = 4 * u.norm + v'.norm + 2 * (sgn * (2 * u.dot v')) := by
    dsimp only [v']; rw [Vec2.norm_subMul]; nlinarith
  have habs_v : |2 * u.dot v| = sgn * (2 * u.dot v) := by
    have hpos : 0 ≤ sgn * (2 * u.dot v) := by linarith
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hpos ⊢; exact abs_of_nonneg hpos
    · simp only [neg_mul, one_mul] at hpos ⊢; rw [abs_of_nonpos (by linarith)]
  rw [habs_v] at hd2_nv
  -- 4*nu + s <= 4*nu + nv' + 2*s => -nv' <= s; and s <= 0 => |s| <= nv'!
  have hlo : -v'.norm ≤ sgn * (2 * u.dot v') := by linarith
  have habs_v' : |2 * u.dot v'| = -(sgn * (2 * u.dot v')) := by
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hd2'_le0 ⊢; exact abs_of_nonpos hd2'_le0
    · simp only [neg_mul, one_mul] at hd2'_le0 ⊢; rw [abs_of_nonneg (by linarith)]; ring
  linarith

/-- Master 1-step potential contraction lemma: for any nonterminal step with `q ≥ 2`,
`R ^ c * phi v' u ≤ phi u v`! -/
private lemma phi_step_core {N_cur N_next D q sgn c : Int} (cnat : Nat)
    (hcnat : (cnat : Int) = c)
    (hcur : 1 ≤ N_cur) (hnext0 : 0 ≤ N_next) (hnext_lt : N_next ≤ N_cur)
    (hD0 : 0 ≤ D) (hD_le : D ≤ N_cur)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hq : q ≥ 2)
    (hcond :
      (q = 2 ∧ sgn = 1 ∧ cnat = 11) ∨
      (q = 3 ∧ sgn = 1 ∧ cnat = 17) ∨
      (q = 3 ∧ sgn = -1 ∧ cnat = 15) ∨
      (q = 4 ∧ sgn = 1 ∧ cnat = 17) ∨
      (q = 4 ∧ sgn = -1 ∧ cnat = 15) ∨
      (q = 5 ∧ sgn = 1 ∧ cnat = 21) ∨
      (q = 5 ∧ sgn = -1 ∧ cnat = 19) ∨
      (q ≥ 6 ∧ sgn = 1 ∧ cnat = 28) ∨
      (q ≥ 6 ∧ sgn = -1 ∧ cnat = 26)) :
    R ^ cnat * ((25 * N_cur + 4 * N_next - 2 * D : Int) : ℚ) ≤
      ((25 * (q^2 * N_cur + N_next + q * sgn * D) + 4 * N_cur - 2 * (2 * q * N_cur + sgn * D) : Int) : ℚ) := by
  have hcur_q : (1 : ℚ) ≤ (N_cur : ℚ) := by exact_mod_cast hcur
  have hnext0_q : (0 : ℚ) ≤ (N_next : ℚ) := by exact_mod_cast hnext0
  have hnext_q : (N_next : ℚ) ≤ (N_cur : ℚ) := by exact_mod_cast hnext_lt
  have hD0_q : (0 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD0
  have hD_q : (D : ℚ) ≤ (N_cur : ℚ) := by exact_mod_cast hD_le
  rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ <;> push_cast
  · -- q = 2, sgn = 1, c = 11
    have hR : R ^ 11 ≤ 384 / 100 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 : R ^ 11 * (25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ)) ≤
        (384 / 100) * (25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ)) :=
      mul_le_mul_of_nonneg_right hR hphi_pos
    -- Check linear combination at corners: 96*N + 25*Nn + 48*D vs 96*N + 15.36*Nn - 7.68*D
    linarith
  · -- q = 3, sgn = 1, c = 17
    have hR : R ^ 17 ≤ 8 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    linarith
  · -- q = 3, sgn = -1, c = 15
    have hR : R ^ 15 ≤ 626 / 100 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    -- Need (6.26)*(25*N + 4*Nn - 2*D) <= 217*N + 25*Nn - 73*D
    -- i.e. 156.5*N + 25.04*Nn - 12.52*D <= 217*N + 25*Nn - 73*D
    -- Wait: coeff of Nn is 25.04 vs 25, so 0.04*Nn <= 0.04*N!
    -- Check: 217 - 156.5 - 0.04 - (73 - 12.52) = 60.46 - 60.48 = -0.02! Use exact R^15 <= 6255 / 1000!
    have hR' : R ^ 15 ≤ 6255 / 1000 := by unfold R; norm_num
    have h1' := mul_le_mul_of_nonneg_right hR' hphi_pos
    linarith
  · -- q = 4, sgn = 1, c = 17
    have hR : R ^ 17 ≤ 8 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    linarith
  · -- q = 4, sgn = -1, c = 15
    have hR : R ^ 15 ≤ 626 / 100 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    linarith
  · -- q = 5, sgn = 1, c = 21
    have hR : R ^ 21 ≤ 14 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    linarith
  · -- q = 5, sgn = -1, c = 19
    have hR : R ^ 19 ≤ 11 := by unfold R; norm_num
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    linarith
  · -- q ≥ 6, sgn = 1, c = 28
    have hR : R ^ 28 ≤ 31 := by unfold R; norm_num
    have hq_q : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq6
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    have hq2 : (876 : ℚ) * (N_cur : ℚ) ≤ (25 * (q : ℚ)^2 - 4 * (q : ℚ)) * (N_cur : ℚ) := by
      have : (876 : ℚ) ≤ 25 * (q : ℚ)^2 - 4 * (q : ℚ) := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have hqd : (0 : ℚ) ≤ (25 * (q : ℚ) - 2) * (D : ℚ) := by nlinarith
    linarith
  · -- q ≥ 6, sgn = -1, c = 26
    have hR : R ^ 26 ≤ 25 := by unfold R; norm_num
    have hq_q : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq6
    have hphi_pos : (0 : ℚ) ≤ 25 * (N_cur : ℚ) + 4 * (N_next : ℚ) - 2 * (D : ℚ) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hR hphi_pos
    have hqd : (25 * (q : ℚ) - 2) * (D : ℚ) ≤ (25 * (q : ℚ) - 2) * (N_cur : ℚ) := by
      exact mul_le_mul_of_nonneg_left hD_q (by linarith)
    have hq2 : (728 : ℚ) * (N_cur : ℚ) ≤ (25 * (q : ℚ)^2 - 29 * (q : ℚ) + 2) * (N_cur : ℚ) := by
      have : (728 : ℚ) ≤ 25 * (q : ℚ)^2 - 29 * (q : ℚ) + 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    linarith

/-- Vector-level potential contraction step for `v' = v.subMul (sgn * q) u`. -/
theorem phi_step_vec {u v : Vec2} {sgn q : Int} {cnat : Nat}
    (hsgn : sgn = 1 ∨ sgn = -1) (hq : 2 ≤ q)
    (hnu : 1 ≤ u.norm) (hv'_lt : (v.subMul (sgn * q) u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul (sgn * q) u)| ≤ u.norm)
    (ssame : Int) (hsame_eq : ssame = 1 ∨ ssame = -1)
    (hd2'_sign : sgn * (2 * u.dot (v.subMul (sgn * q) u)) = ssame * |2 * u.dot (v.subMul (sgn * q) u)|)
    (hcond :
      (q = 2 ∧ ssame = 1 ∧ cnat = 11) ∨
      (q = 3 ∧ ssame = 1 ∧ cnat = 17) ∨
      (q = 3 ∧ ssame = -1 ∧ cnat = 15) ∨
      (q = 4 ∧ ssame = 1 ∧ cnat = 17) ∨
      (q = 4 ∧ ssame = -1 ∧ cnat = 15) ∨
      (q = 5 ∧ ssame = 1 ∧ cnat = 21) ∨
      (q = 5 ∧ ssame = -1 ∧ cnat = 19) ∨
      (q ≥ 6 ∧ ssame = 1 ∧ cnat = 28) ∨
      (q ≥ 6 ∧ ssame = -1 ∧ cnat = 26)) :
    R ^ cnat * (phi (v.subMul (sgn * q) u) u : ℚ) ≤ (phi u v : ℚ) := by
  set v' := v.subMul (sgn * q) u
  set D := |2 * u.dot v'|
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * D := by
    have h1 : v'.norm = v.norm - (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) :=
      Vec2.norm_subMul u v (sgn * q)
    have h2 : 2 * u.dot v' = 2 * u.dot v - 2 * (sgn * q) * u.norm :=
      d2_subMul u v (sgn * q)
    have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) =
        q^2 * u.norm + q * (sgn * (2 * u.dot v')) := by
      rcases hsgn with rfl | rfl <;> (rw [h2]; ring)
    rw [hd2'_sign] at h3
    linarith
  have hd2_v : |2 * u.dot v| = 2 * q * u.norm + ssame * D := by
    have h2 : sgn * (2 * u.dot v) = 2 * q * u.norm + ssame * D := by
      have hsub : 2 * u.dot v' = 2 * u.dot v - 2 * (sgn * q) * u.norm := d2_subMul u v (sgn * q)
      rcases hsgn with rfl | rfl <;> linarith [hd2'_sign]
    have hpos : 0 ≤ 2 * q * u.norm + ssame * D := by
      rcases hsame_eq with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have h3 : |2 * u.dot v| = |sgn * (2 * u.dot v)| := by rw [abs_mul sgn, hsgn_abs, one_mul]
    rw [h3, h2, abs_of_nonneg hpos]
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hphi_v' : phi v' u = 25 * u.norm + 4 * v'.norm - 2 * D := by
    unfold phi; rw [hcomm]
  have hphi_u : phi u v = 25 * (q^2 * u.norm + v'.norm + q * ssame * D) +
      4 * u.norm - 2 * (2 * q * u.norm + ssame * D) := by
    unfold phi; rw [hnv, hd2_v]
  rw [hphi_v', hphi_u]
  exact phi_step_core cnat rfl hnu v'.norm_nonneg (le_of_lt hv'_lt)
    (abs_nonneg _) hd2'_le hsame_eq hq hcond

/-- Base-case potential bounds for all terminal exits! -/
theorem phi_exit_small {u v : Vec2} (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hd2 : |2 * u.dot v| ≤ v.norm) :
    R ^ 5 * baseR ≤ (phi u v : ℚ) := by
  have h1 : (50 : Int) ≤ phi u v := by unfold phi; omega
  have h2 : R ^ 5 * baseR = 50 := by unfold baseR R; norm_num
  rw [h2]; exact_mod_cast h1

theorem phi_exit_ge_u {u v : Vec2} {q : Int} {tc : Nat}
    (hnu : 1 ≤ u.norm) (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hcase :
      (q = 2 ∧ tc = 8 ∧ 3 * u.norm < |2 * u.dot v| ∧ u.norm ≤ v.norm - 2 * (|2 * u.dot v| - 2 * u.norm)) ∨
      (q = 3 ∧ tc = 11 ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
      (q = 4 ∧ tc = 11 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
      (q = 5 ∧ tc = 15 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
      (6 ≤ q ∧ tc = 21 ∧ (2 * q - 1) * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - q * (|2 * u.dot v| - q * u.norm))) :
    R ^ tc * baseR ≤ (phi u v : ℚ) := by
  rcases hcase with ⟨_, rfl, hd, hnv⟩ | ⟨_, rfl, hd, hnv⟩ | ⟨_, rfl, hd, hnv⟩ |
      ⟨_, rfl, hd, hnv⟩ | ⟨hq6, rfl, hd, hnv⟩
  · have hp : (119 : Int) ≤ phi u v := by unfold phi; omega
    have hR : R ^ 8 * baseR ≤ 119 := by unfold baseR R; norm_num
    linarith [show (119 : ℚ) ≤ (phi u v : ℚ) by exact_mod_cast hp]
  · have hp : (165 : Int) ≤ phi u v := by unfold phi; omega
    have hR : R ^ 11 * baseR ≤ 165 := by unfold baseR R; norm_num
    linarith [show (165 : ℚ) ≤ (phi u v : ℚ) by exact_mod_cast hp]
  · have hp : (303 : Int) ≤ phi u v := by unfold phi; omega
    have hR : R ^ 11 * baseR ≤ 303 := by unfold baseR R; norm_num
    linarith [show (303 : ℚ) ≤ (phi u v : ℚ) by exact_mod_cast hp]
  · have hp : (487 : Int) ≤ phi u v := by unfold phi; omega
    have hR : R ^ 15 * baseR ≤ 487 := by unfold baseR R; norm_num
    linarith [show (487 : ℚ) ≤ (phi u v : ℚ) by exact_mod_cast hp]
  · have hnv31 : 31 * u.norm ≤ v.norm := by
      have h1 : (q^2 - q + 1) * u.norm ≤ v.norm := by nlinarith
      have h2 : 31 ≤ q^2 - q + 1 := by nlinarith
      nlinarith
    have hp : (717 : Int) ≤ phi u v := by unfold phi; linarith
    have hR : R ^ 21 * baseR ≤ 717 := by unfold baseR R; norm_num
    linarith [show (717 : ℚ) ≤ (phi u v : ℚ) by exact_mod_cast hp]

theorem phi_exit_q2_v {u v : Vec2} {sgn : Int} (hsgn : sgn = 1 ∨ sgn = -1)
    (hv'_pos : 1 ≤ (v.subMul (sgn * 2) u).norm)
    (hv'_lt : (v.subMul (sgn * 2) u).norm < u.norm)
    (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hd2_gt : 3 * u.norm < sgn * (2 * u.dot v))
    (hd2'_le0 : sgn * (2 * u.dot (v.subMul (sgn * 2) u)) ≤ 0) :
    R ^ 12 * baseR ≤ (phi u v : ℚ) := by
  set v' := v.subMul (sgn * 2) u
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hred := q2_sign_exit u v sgn hsgn hd2_nv hd2_gt hd2'_le0
  have hd2_id : sgn * (2 * u.dot v) = 4 * u.norm + sgn * (2 * u.dot v') := by
    dsimp only [v']; rw [d2_subMul]; nlinarith
  have hnv_id : v.norm = 4 * u.norm + v'.norm + 2 * (sgn * (2 * u.dot v')) := by
    dsimp only [v']; rw [Vec2.norm_subMul]; nlinarith
  have habs_v : |2 * u.dot v| = sgn * (2 * u.dot v) := by
    have hpos : 0 ≤ sgn * (2 * u.dot v) := by linarith
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hpos ⊢; exact abs_of_nonneg hpos
    · simp only [neg_mul, one_mul] at hpos ⊢; rw [abs_of_nonpos (by linarith)]
  have hlo : -v'.norm ≤ sgn * (2 * u.dot v') := by
    have h1 := (abs_le.mp hred).1
    rcases hsgn with rfl | rfl <;> linarith [(abs_le.mp hred).1, (abs_le.mp hred).2]
  have hp : (169 : Int) ≤ phi u v := by
    unfold phi; rw [habs_v, hd2_id, hnv_id]; omega
  have hR : R ^ 12 * baseR ≤ 169 := by unfold baseR R; norm_num
  linarith [show (169 : ℚ) ≤ (phi u v : ℚ) by exact_mod_cast hp]

/-- Round 0 upper bound: `R^c0 * phi v' u ≤ (R^15 / 2) * 25 * v.norm`. -/
theorem phi_round0_bound {u v : Vec2} {q : Int} {c0 : Nat}
    (hnu : 1 ≤ u.norm) (hle : u.norm ≤ v.norm)
    (hv'_lt : (v.subMul q u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
    (hcase :
      (q = 1 ∧ c0 = 9 ∧ 0 ≤ 2 * u.dot (v.subMul 1 u)) ∨
      (q = 2 ∧ c0 = 15) ∨
      (q = 3 ∧ c0 = 21) ∨
      (q = 4 ∧ c0 = 21) ∨
      (q = 5 ∧ c0 = 25) ∨
      (6 ≤ q ∧ c0 = 32)) :
    R ^ c0 * (phi (v.subMul q u) u : ℚ) ≤ (R ^ 15 / 2) * (25 * (v.norm : ℚ)) := by
  set v' := v.subMul q u
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * (2 * u.dot v') := by
    have h1 : v'.norm = v.norm - q * (2 * u.dot v - q * u.norm) := Vec2.norm_subMul u v q
    have h2 : 2 * u.dot v' = 2 * u.dot v - 2 * q * u.norm := d2_subMul u v q
    have h3 : q * (2 * u.dot v - q * u.norm) = q^2 * u.norm + q * (2 * u.dot v - 2 * q * u.norm) := by ring
    rw [← h2] at h3
    linarith
  have hphi_eq : phi v' u = 25 * u.norm + 4 * v'.norm - 2 * |2 * u.dot v'| := by
    unfold phi; rw [hcomm]
  have hv'_nn : 0 ≤ v'.norm := v'.norm_nonneg
  have hphi_nn : (0 : ℚ) ≤ (phi v' u : ℚ) := by
    have : (0 : Int) ≤ phi v' u := by rw [hphi_eq]; linarith [(abs_le.mp hd2'_le).2]
    exact_mod_cast this
  have hnv_nn : (0 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show 0 ≤ v.norm by linarith)
  rcases hcase with ⟨rfl, rfl, hpos⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq6, rfl⟩
  · -- q = 1, c0 = 9, d2' >= 0 => v.norm = u.norm + v'.norm + d2', phi <= 25*v.norm
    have hle_phi : phi v' u ≤ 25 * v.norm := by
      rw [hphi_eq, hnv, abs_of_nonneg hpos]; linarith
    have hle_q : (phi v' u : ℚ) ≤ 25 * (v.norm : ℚ) := by exact_mod_cast hle_phi
    have hR : R ^ 9 ≤ R ^ 15 / 2 := by unfold R; norm_num
    calc R ^ 9 * (phi v' u : ℚ) ≤ R ^ 9 * (25 * (v.norm : ℚ)) :=
          mul_le_mul_of_nonneg_left hle_q (pow_nonneg (le_of_lt R_pos) 9)
      _ ≤ (R ^ 15 / 2) * (25 * (v.norm : ℚ)) :=
          mul_le_mul_of_nonneg_right hR (by linarith)
  · -- q = 2, c0 = 15 => v.norm >= 2*u.norm + v'.norm => 2*phi <= 25*v.norm
    have hlo : -u.norm ≤ 2 * u.dot v' := (abs_le.mp hd2'_le).1
    have hle_phi : 2 * phi v' u ≤ 25 * v.norm := by
      rw [hphi_eq, hnv]; linarith [abs_nonneg (2 * u.dot v')]
    have hle_q : (phi v' u : ℚ) ≤ (25 * (v.norm : ℚ)) / 2 := by
      have : (2 : ℚ) * (phi v' u : ℚ) ≤ 25 * (v.norm : ℚ) := by exact_mod_cast hle_phi
      linarith
    have := mul_le_mul_of_nonneg_left hle_q (pow_nonneg (le_of_lt R_pos) 15)
    linarith
  · -- q = 3, c0 = 21 => v.norm >= 6*u.norm + v'.norm => 6*phi <= 25*v.norm
    have hlo : -u.norm ≤ 2 * u.dot v' := (abs_le.mp hd2'_le).1
    have hle_phi : 6 * phi v' u ≤ 25 * v.norm := by
      rw [hphi_eq, hnv]; linarith [abs_nonneg (2 * u.dot v')]
    have hle_q : (phi v' u : ℚ) ≤ (25 * (v.norm : ℚ)) / 6 := by
      have : (6 : ℚ) * (phi v' u : ℚ) ≤ 25 * (v.norm : ℚ) := by exact_mod_cast hle_phi
      linarith
    have hR : R ^ 21 / 6 ≤ R ^ 15 / 2 := by unfold R; norm_num
    have h1 := mul_le_mul_of_nonneg_left hle_q (pow_nonneg (le_of_lt R_pos) 21)
    have h2 := mul_le_mul_of_nonneg_right hR (show 0 ≤ 25 * (v.norm : ℚ) by linarith)
    linarith
  · -- q = 4, c0 = 21 => v.norm >= 12*u.norm, phi <= 29*u.norm => 12*phi <= 29*v.norm
    have hlo : -u.norm ≤ 2 * u.dot v' := (abs_le.mp hd2'_le).1
    have hle_phi : 12 * phi v' u ≤ 29 * v.norm := by
      rw [hphi_eq, hnv]; linarith [abs_nonneg (2 * u.dot v')]
    have hle_q : (phi v' u : ℚ) ≤ (29 / 12) * (v.norm : ℚ) := by
      have : (12 : ℚ) * (phi v' u : ℚ) ≤ 29 * (v.norm : ℚ) := by exact_mod_cast hle_phi
      linarith
    have hR : R ^ 21 * (29 / 12) ≤ (R ^ 15 / 2) * 25 := by unfold R; norm_num
    have h1 := mul_le_mul_of_nonneg_left hle_q (pow_nonneg (le_of_lt R_pos) 21)
    have h2 := mul_le_mul_of_nonneg_right hR hnv_nn
    linarith
  · -- q = 5, c0 = 25 => v.norm >= 20*u.norm, phi <= 29*u.norm => 20*phi <= 29*v.norm
    have hlo : -u.norm ≤ 2 * u.dot v' := (abs_le.mp hd2'_le).1
    have hle_phi : 20 * phi v' u ≤ 29 * v.norm := by
      rw [hphi_eq, hnv]; linarith [abs_nonneg (2 * u.dot v')]
    have hle_q : (phi v' u : ℚ) ≤ (29 / 20) * (v.norm : ℚ) := by
      have : (20 : ℚ) * (phi v' u : ℚ) ≤ 29 * (v.norm : ℚ) := by exact_mod_cast hle_phi
      linarith
    have hR : R ^ 25 * (29 / 20) ≤ (R ^ 15 / 2) * 25 := by unfold R; norm_num
    have h1 := mul_le_mul_of_nonneg_left hle_q (pow_nonneg (le_of_lt R_pos) 25)
    have h2 := mul_le_mul_of_nonneg_right hR hnv_nn
    linarith
  · -- q ≥ 6, c0 = 32 => v.norm >= 30*u.norm, phi <= 29*u.norm => 30*phi <= 29*v.norm
    have hlo : -u.norm ≤ 2 * u.dot v' := (abs_le.mp hd2'_le).1
    have hnv30 : 30 * u.norm ≤ v.norm := by
      have h1 : (q^2 - q) * u.norm ≤ v.norm := by nlinarith
      have h2 : 30 ≤ q^2 - q := by nlinarith
      nlinarith
    have hle_phi : 30 * phi v' u ≤ 29 * v.norm := by
      rw [hphi_eq]; linarith [abs_nonneg (2 * u.dot v')]
    have hle_q : (phi v' u : ℚ) ≤ (29 / 30) * (v.norm : ℚ) := by
      have : (30 : ℚ) * (phi v' u : ℚ) ≤ 29 * (v.norm : ℚ) := by exact_mod_cast hle_phi
      linarith
    have hR : R ^ 32 * (29 / 30) ≤ (R ^ 15 / 2) * 25 := by unfold R; norm_num
    have h1 := mul_le_mul_of_nonneg_left hle_q (pow_nonneg (le_of_lt R_pos) 32)
    have h2 := mul_le_mul_of_nonneg_right hR hnv_nn
    linarith

/-- Closing numeric theorem: any run with `R ^ C * baseR ≤ (R ^ 15 / 2) * 25 * (2 * 131071^2)`
must satisfy `C ≤ 207`! -/
theorem cycles_le_207 {C : Nat}
    (h : R ^ C * baseR ≤ (R ^ 15 / 2) * (25 * ((2 * 131071^2 : Int) : ℚ))) :
    C ≤ 207 := by
  by_contra hgt
  have h208 : 208 ≤ C := by omega
  have hpow : R ^ 208 ≤ R ^ C := pow_le_pow_right₀ R_ge_one h208
  have h1 : R ^ 208 * baseR ≤ R ^ C * baseR :=
    mul_le_mul_of_nonneg_right hpow (le_of_lt baseR_pos)
  have hnum : (R ^ 15 / 2) * (25 * ((2 * 131071^2 : Int) : ℚ)) < R ^ 208 * baseR := by
    unfold baseR R; norm_num
  linarith

end HermiteSVP.Fast244
