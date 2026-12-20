import Submission.Gauss

namespace HermiteSVP.Fast219

open HermiteSVP.Gauss35

def R : ℚ := 573 / 500
def baseR : ℚ := 950
def M_init : ℚ := 720

lemma R_pos : (0 : ℚ) < R := by unfold R; norm_num
lemma R_ge_one : (1 : ℚ) ≤ R := by unfold R; norm_num
lemma baseR_pos : (0 : ℚ) < baseR := by unfold baseR; norm_num

/-- 3-bucket linear potential on `(u, v)` (`u` shorter, `v` longer, `|2*u·v| ≤ v.norm`). -/
def phi1 (u v : Vec2) : ℚ := 1000 * (v.norm : ℚ) - 264 * (u.norm : ℚ) - 25 * ((|2 * u.dot v| : Int) : ℚ)
def phi2 (u v : Vec2) : ℚ := 1053 * (v.norm : ℚ) - 287 * (u.norm : ℚ) - 30 * ((|2 * u.dot v| : Int) : ℚ)
def phi3 (u v : Vec2) : ℚ := 638 * (v.norm : ℚ) - 5417 * (u.norm : ℚ) + 1424 * ((|2 * u.dot v| : Int) : ℚ)

def phiB (u v : Vec2) : ℚ :=
  if |2 * u.dot v| < 5 * u.norm then phi1 u v
  else if |2 * u.dot v| < 7 * u.norm then phi2 u v
  else phi3 u v

/-- Nonterminal bucket predicate on `(u, v)`. -/
def NontermBucket (u v : Vec2) : Prop :=
  (4 * u.norm < |2 * u.dot v| ∧ |2 * u.dot v| < 5 * u.norm ∧ v.norm < 2 * |2 * u.dot v| - 3 * u.norm) ∨
  (5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm ∧ v.norm < 3 * |2 * u.dot v| - 8 * u.norm) ∨
  (7 * u.norm ≤ |2 * u.dot v|)

/-- Exact loop cycle budget postcondition: either terminal exit (with exact exit conditions) or nonterminal with `phiB`. -/
def LoopBudget (c : Nat) (u v : Vec2) : Prop :=
  (c = 5 ∧ |2 * u.dot v| ≤ 3 * u.norm) ∨
  (c = 8 ∧ 3 * u.norm < |2 * u.dot v| ∧ u.norm ≤ v.norm - 2 * (|2 * u.dot v| - 2 * u.norm)) ∨
  (c = 12 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
  (c = 11 ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 13 ∧ 6 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 16 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
  (c = 17 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
  (c = 17 ∧ 11 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 6 * (|2 * u.dot v| - 6 * u.norm)) ∨
  (c = 21 ∧ 13 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 7 * (|2 * u.dot v| - 7 * u.norm)) ∨
  (c = 21 ∧ 15 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 8 * (|2 * u.dot v| - 8 * u.norm)) ∨
  (c = 22 ∧ 17 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 9 * (|2 * u.dot v| - 9 * u.norm)) ∨
  (c = 26 ∧ 91 * u.norm ≤ v.norm) ∨
  (R ^ c * baseR ≤ phiB u v ∧ NontermBucket u v)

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

theorem norm_subMul_d2 (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - q * (2 * u.dot v - q * u.norm) :=
  Vec2.norm_subMul u v q

theorem norm_subMul_pos (u v : Vec2) (q : Int) :
    (v.subMul (-q) u).norm = v.norm - q * (-(2 * u.dot v) - q * u.norm) := by
  rw [Vec2.norm_subMul]; ring

theorem d2_subMul (u v : Vec2) (q : Int) :
    2 * u.dot (v.subMul q u) = 2 * u.dot v - 2 * q * u.norm := by
  rw [Vec2.dot_subMul]; ring

/-- Early exit theorem for `|2*u·v| ≤ 3*u.norm`. -/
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

/-- Sign-preservation exit for `q0 = ±1` at `R0` (ONLY needs `u.norm ≤ v.norm`!). -/
theorem r0_q1_sign_exit (u v : Vec2) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1)
    (hle : u.norm ≤ v.norm)
    (hd2_gt : u.norm < sgn * (2 * u.dot v))
    (hd2'_le0 : sgn * (2 * u.dot (v.subMul sgn u)) ≤ 0) :
    |2 * u.dot (v.subMul sgn u)| ≤ (v.subMul sgn u).norm := by
  set v' := v.subMul sgn u
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd2_id : sgn * (2 * u.dot v) = 2 * u.norm + sgn * (2 * u.dot v') := by
    rcases hsgn with rfl | rfl <;> (dsimp only [v']; rw [d2_subMul]; ring)
  have hnv_id : v.norm = u.norm + v'.norm + sgn * (2 * u.dot v') := by
    rcases hsgn with rfl | rfl
    · have h1 := Vec2.norm_subMul u v 1
      have h2 := d2_subMul u v 1
      dsimp only [v']; linarith
    · have h1 := Vec2.norm_subMul u v (-1)
      have h2 := d2_subMul u v (-1)
      dsimp only [v']; linarith
  have habs_v' : |2 * u.dot v'| = -(sgn * (2 * u.dot v')) := by
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hd2'_le0 ⊢; exact abs_of_nonpos hd2'_le0
    · simp only [neg_mul, one_mul] at hd2'_le0 ⊢; rw [abs_of_nonneg (by linarith)]; ring
  linarith

/-- Sign-preservation exit for `q = ±2` in main loop! -/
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
  have hlo : -v'.norm ≤ sgn * (2 * u.dot v') := by linarith
  have habs_v' : |2 * u.dot v'| = -(sgn * (2 * u.dot v')) := by
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hd2'_le0 ⊢; exact abs_of_nonpos hd2'_le0
    · simp only [neg_mul, one_mul] at hd2'_le0 ⊢; rw [abs_of_nonneg (by linarith)]; ring
  linarith

private lemma amgm_tangent {N y D : ℚ} (_hN : 0 < N) (hCS : D ^ 2 ≤ 4 * N * y) (t0 : ℚ) :
    (t0 / 2) * D - (t0 ^ 2 / 4) * N ≤ y := by
  have hsq : 0 ≤ (D - t0 * N) ^ 2 := sq_nonneg _
  nlinarith

private lemma cs_bound_5 {N y D : ℚ} (hN : 0 < N) (hD : 0 ≤ D) (hCS : D ^ 2 ≤ 4 * N * y)
    (h5 : 5 * y ≤ D) : 5 * D ≤ 4 * N := by
  by_cases h0 : D = 0
  · linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm h0)
    have : 5 * D ^ 2 ≤ 4 * N * D := by nlinarith
    nlinarith

private lemma cs_bound_7 {N y D : ℚ} (hN : 0 < N) (hD : 0 ≤ D) (hCS : D ^ 2 ≤ 4 * N * y)
    (h7 : 7 * y ≤ D) : 7 * D ≤ 4 * N := by
  by_cases h0 : D = 0
  · linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm h0)
    have : 7 * D ^ 2 ≤ 4 * N * D := by nlinarith
    nlinarith

def MainCond (q sgn : Int) (cnat : Nat) : Prop :=
  (q = 2 ∧ sgn = 1 ∧ cnat = 11) ∨
  (q = 3 ∧ sgn = -1 ∧ cnat = 14) ∨ (q = 3 ∧ sgn = 1 ∧ cnat = 17) ∨
  (q = 4 ∧ sgn = -1 ∧ cnat = 19) ∨ (q = 4 ∧ sgn = 1 ∧ cnat = 21) ∨
  (q = 5 ∧ sgn = -1 ∧ cnat = 21) ∨ (q = 5 ∧ sgn = 1 ∧ cnat = 23) ∨
  (q = 6 ∧ sgn = 1 ∧ cnat = 22) ∨ (q = 6 ∧ sgn = -1 ∧ cnat = 24) ∨
  (q = 7 ∧ sgn = -1 ∧ cnat = 25) ∨ (q = 7 ∧ sgn = 1 ∧ cnat = 27) ∨
  (q = 8 ∧ sgn = -1 ∧ cnat = 24) ∨ (q = 8 ∧ sgn = 1 ∧ cnat = 26) ∨
  (q = 9 ∧ sgn = -1 ∧ cnat = 26) ∨ (q = 9 ∧ sgn = 1 ∧ cnat = 28) ∨
  (10 ≤ q ∧ sgn = -1 ∧ cnat = 31) ∨ (10 ≤ q ∧ sgn = 1 ∧ cnat = 33)

def R0Cond (q sgn : Int) (c0 : Nat) : Prop :=
  (q = 1 ∧ sgn = 1 ∧ c0 = 8) ∨
  (q = 2 ∧ sgn = -1 ∧ c0 = 12) ∨ (q = 2 ∧ sgn = 1 ∧ c0 = 14) ∨
  (q = 3 ∧ sgn = -1 ∧ c0 = 18) ∨ (q = 3 ∧ sgn = 1 ∧ c0 = 21) ∨
  (q = 4 ∧ sgn = -1 ∧ c0 = 23) ∨ (q = 4 ∧ sgn = 1 ∧ c0 = 25) ∨
  (q = 5 ∧ sgn = -1 ∧ c0 = 25) ∨ (q = 5 ∧ sgn = 1 ∧ c0 = 27) ∨
  (q = 6 ∧ sgn = 1 ∧ c0 = 26) ∨ (q = 6 ∧ sgn = -1 ∧ c0 = 28) ∨
  (q = 7 ∧ sgn = -1 ∧ c0 = 29) ∨ (q = 7 ∧ sgn = 1 ∧ c0 = 31) ∨
  (q = 8 ∧ sgn = -1 ∧ c0 = 28) ∨ (q = 8 ∧ sgn = 1 ∧ c0 = 30) ∨
  (q = 9 ∧ sgn = -1 ∧ c0 = 30) ∨ (q = 9 ∧ sgn = 1 ∧ c0 = 32) ∨
  (10 ≤ q ∧ sgn = -1 ∧ c0 = 35) ∨ (10 ≤ q ∧ sgn = 1 ∧ c0 = 37)

private lemma main_step_2_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 11 * nextPhi ≤ 1000 * (4 * N + y + 2 * D) + (-264) * N + (-25) * (4 * N + 1 * D) := by
  have hR : R ^ 11 ≤ (1791 / 400 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (349 / 1000 : ℚ)
    linarith

private lemma main_step_3_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 14 * nextPhi ≤ 1053 * (9 * N + y + -3 * D) + (-287) * N + (-30) * (6 * N + -1 * D) := by
  have hR : R ^ 14 ≤ (67389 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (1 : ℚ)
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 5 : ℚ)
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma main_step_3_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 17 * nextPhi ≤ 1053 * (9 * N + y + 3 * D) + (-287) * N + (-30) * (6 * N + 1 * D) := by
  have hR : R ^ 17 ≤ (6339 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (101 / 250 : ℚ)
    linarith

private lemma main_step_4_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 19 * nextPhi ≤ 638 * (16 * N + y + -4 * D) + (-5417) * N + (1424) * (8 * N + -1 * D) := by
  have hR : R ^ 19 ≤ (66601 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 5 : ℚ)
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma main_step_4_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 21 * nextPhi ≤ 638 * (16 * N + y + 4 * D) + (-5417) * N + (1424) * (8 * N + 1 * D) := by
  have hR : R ^ 21 ≤ (21867 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (439 / 1000 : ℚ)
    linarith

private lemma main_step_5_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 21 * nextPhi ≤ 638 * (25 * N + y + -5 * D) + (-5417) * N + (1424) * (10 * N + -1 * D) := by
  have hR : R ^ 21 ≤ (21867 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma main_step_5_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * nextPhi ≤ 638 * (25 * N + y + 5 * D) + (-5417) * N + (1424) * (10 * N + 1 * D) := by
  have hR : R ^ 23 ≤ (114873 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (449 / 1000 : ℚ)
    linarith

private lemma main_step_6_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * nextPhi ≤ 638 * (36 * N + y + 6 * D) + (-5417) * N + (1424) * (12 * N + 1 * D) := by
  have hR : R ^ 22 ≤ (50119 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_6_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 24 * nextPhi ≤ 638 * (36 * N + y + -6 * D) + (-5417) * N + (1424) * (12 * N + -1 * D) := by
  have hR : R ^ 24 ≤ (32911 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma main_step_7_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 25 * nextPhi ≤ 638 * (49 * N + y + -7 * D) + (-5417) * N + (1424) * (14 * N + -1 * D) := by
  have hR : R ^ 25 ≤ (18858 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma main_step_7_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 27 * nextPhi ≤ 638 * (49 * N + y + 7 * D) + (-5417) * N + (1424) * (14 * N + 1 * D) := by
  have hR : R ^ 27 ≤ (79253 / 2000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (469 / 1000 : ℚ)
    linarith

private lemma main_step_8_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 24 * nextPhi ≤ 638 * (64 * N + y + -8 * D) + (-5417) * N + (1424) * (16 * N + -1 * D) := by
  have hR : R ^ 24 ≤ (32911 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_8_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 26 * nextPhi ≤ 638 * (64 * N + y + 8 * D) + (-5417) * N + (1424) * (16 * N + 1 * D) := by
  have hR : R ^ 26 ≤ (345781 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_9_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 26 * nextPhi ≤ 638 * (81 * N + y + -9 * D) + (-5417) * N + (1424) * (18 * N + -1 * D) := by
  have hR : R ^ 26 ≤ (345781 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_9_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 28 * nextPhi ≤ 638 * (81 * N + y + 9 * D) + (-5417) * N + (1424) * (18 * N + 1 * D) := by
  have hR : R ^ 28 ≤ (454119 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_10_m {q : Int} (hq : 10 ≤ q) {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 31 * nextPhi ≤ 638 * ((q : ℚ)^2 * N + y + (q : ℚ) * (-1 : ℚ) * D) - 5417 * N + 1424 * (2 * (q : ℚ) * N + (-1 : ℚ) * D) := by
  have hqq : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hmono : 638 * (100 * N + y + 10 * (-1 : ℚ) * D) - 5417 * N + 1424 * (20 * N + (-1 : ℚ) * D) ≤
      638 * ((q : ℚ)^2 * N + y + (q : ℚ) * (-1 : ℚ) * D) - 5417 * N + 1424 * (2 * (q : ℚ) * N + (-1 : ℚ) * D) := by
    have h1 : (0 : ℚ) ≤ ((q : ℚ) - 10) * ((638 * ((q : ℚ) + 10) + 2848) * N + 638 * (-1 : ℚ) * D) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  suffices h10 : R ^ 31 * nextPhi ≤ 638 * (100 * N + y + 10 * (-1 : ℚ) * D) - 5417 * N + 1424 * (20 * N + (-1 : ℚ) * D) by
    linarith
  have hR : R ^ 31 ≤ (170869 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (113 / 200 : ℚ)
    linarith

private lemma main_step_10_p {q : Int} (hq : 10 ≤ q) {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ 638 * ((q : ℚ)^2 * N + y + (q : ℚ) * (1 : ℚ) * D) - 5417 * N + 1424 * (2 * (q : ℚ) * N + (1 : ℚ) * D) := by
  have hqq : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hmono : 638 * (100 * N + y + 10 * (1 : ℚ) * D) - 5417 * N + 1424 * (20 * N + (1 : ℚ) * D) ≤
      638 * ((q : ℚ)^2 * N + y + (q : ℚ) * (1 : ℚ) * D) - 5417 * N + 1424 * (2 * (q : ℚ) * N + (1 : ℚ) * D) := by
    have h1 : (0 : ℚ) ≤ ((q : ℚ) - 10) * ((638 * ((q : ℚ) + 10) + 2848) * N + 638 * (1 : ℚ) * D) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  suffices h10 : R ^ 33 * nextPhi ≤ 638 * (100 * N + y + 10 * (1 : ℚ) * D) - 5417 * N + 1424 * (20 * N + (1 : ℚ) * D) by
    linarith
  have hR : R ^ 33 ≤ (44881 / 500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (493 / 1000 : ℚ)
    linarith

/-- Master vector-level nonterminal potential contraction for `Fast219`. -/
theorem phi_step_vec {u v : Vec2} {sgn q : Int} {cnat : Nat}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hnu : 1 ≤ u.norm) (hv'_lt : (v.subMul (sgn * q) u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul (sgn * q) u)| ≤ u.norm)
    (ssame : Int) (hsame_eq : ssame = 1 ∨ ssame = -1)
    (hd2'_sign : sgn * (2 * u.dot (v.subMul (sgn * q) u)) = ssame * |2 * u.dot (v.subMul (sgn * q) u)|)
    (hcond : MainCond q ssame cnat)
    (hd2_bucket :
      (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
      (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
      (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|))
    (hnb : NontermBucket (v.subMul (sgn * q) u) u) :
    R ^ cnat * phiB (v.subMul (sgn * q) u) u ≤ phiB u v := by
  set v' := v.subMul (sgn * q) u
  set D := |2 * u.dot v'|
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := by
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩ <;> omega
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * D := by
    have h1 : v'.norm = v.norm - (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) :=
      Vec2.norm_subMul u v (sgn * q)
    have h2 : 2 * u.dot v' = 2 * u.dot v - 2 * (sgn * q) * u.norm :=
      d2_subMul u v (sgn * q)
    have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) =
        q^2 * u.norm + q * (sgn * (2 * u.dot v')) := by
      rcases hsgn with rfl | rfl <;> (rw [h2]; ring)
    rw [hd2'_sign] at h3; linarith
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
  have hCS_int : D ^ 2 ≤ 4 * u.norm * v'.norm := by
    have h1 : (u.dot v') ^ 2 ≤ u.norm * v'.norm := by
      unfold Vec2.dot Vec2.norm; nlinarith [sq_nonneg (u.x * v'.y - u.y * v'.x)]
    have h2 : D ^ 2 = 4 * (u.dot v') ^ 2 := by dsimp only [D]; rw [sq_abs]; ring
    linarith
  have hN : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
  have hy0 : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
  have hD0 : (0 : ℚ) ≤ (D : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
  have hDle : (D : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
  have hCS : (D : ℚ) ^ 2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := by exact_mod_cast hCS_int
  have hbk :
      (phiB v' u = 1000 * (u.norm : ℚ) - 264 * (v'.norm : ℚ) - 25 * (D : ℚ) ∧
        4 * (v'.norm : ℚ) ≤ (D : ℚ) ∧ (D : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * (D : ℚ) - 3 * (v'.norm : ℚ)) ∨
      (phiB v' u = 1053 * (u.norm : ℚ) - 287 * (v'.norm : ℚ) - 30 * (D : ℚ) ∧
        5 * (v'.norm : ℚ) ≤ (D : ℚ) ∧ (D : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * (D : ℚ) - 8 * (v'.norm : ℚ)) ∨
      (phiB v' u = 638 * (u.norm : ℚ) - 5417 * (v'.norm : ℚ) + 1424 * (D : ℚ) ∧
        7 * (v'.norm : ℚ) ≤ (D : ℚ)) := by
    unfold NontermBucket at hnb
    rcases hnb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h1
    · left
      have hphi : phiB v' u = phi1 v' u := by unfold phiB; rw [if_pos h2]
      rw [hphi]; unfold phi1; rw [hcomm] at h1 h2 h3 ⊢
      exact ⟨rfl, by exact_mod_cast le_of_lt h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩
    · right; left
      have hphi : phiB v' u = phi2 v' u := by unfold phiB; rw [if_neg (by omega), if_pos h2]
      rw [hphi]; unfold phi2; rw [hcomm] at h1 h2 h3 ⊢
      exact ⟨rfl, by exact_mod_cast h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩
    · right; right
      have hphi : phiB v' u = phi3 v' u := by have := v'.norm_nonneg; unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
      rw [hphi]; unfold phi3; rw [hcomm] at h1 ⊢
      exact ⟨rfl, by exact_mod_cast h1⟩
  rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨hq10, rfl, rfl⟩ | ⟨hq10, rfl, rfl⟩
  · have hph : phiB u v = phi1 u v := by unfold phiB; rw [if_pos (hd2_bucket.1 rfl)]
    rw [hph]; unfold phi1; rw [hnv, hd2_v]; push_cast
    have h := main_step_2_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h3 := hd2_bucket.2.1 rfl
    have hph : phiB u v = phi2 u v := by unfold phiB; rw [if_neg (by omega), if_pos h3.2]
    rw [hph]; unfold phi2; rw [hnv, hd2_v]; push_cast
    have h := main_step_3_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h3 := hd2_bucket.2.1 rfl
    have hph : phiB u v = phi2 u v := by unfold phiB; rw [if_neg (by omega), if_pos h3.2]
    rw [hph]; unfold phi2; rw [hnv, hd2_v]; push_cast
    have h := main_step_3_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_4_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_4_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_5_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_5_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_6_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_6_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_7_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_7_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_8_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_8_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_9_m hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_9_p hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_10_m hq10 hN hy0 hD0 hDle hCS hbk
    linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have h := main_step_10_p hq10 hN hy0 hD0 hDle hCS hbk
    linarith

/-- Every terminal exit with `tc ≥ 8` satisfies `R ^ tc * baseR ≤ 812 * v.norm`. -/
private lemma term_ge8_le_812 {u v : Vec2} {tc : Nat}
    (hnu : 1 ≤ u.norm) (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hterm :
      (tc = 8 ∧ 3 * u.norm < |2 * u.dot v| ∧ u.norm ≤ v.norm - 2 * (|2 * u.dot v| - 2 * u.norm)) ∨
      (tc = 12 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
      (tc = 11 ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
      (tc = 13 ∧ 6 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
      (tc = 16 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
      (tc = 17 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
      (tc = 17 ∧ 11 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 6 * (|2 * u.dot v| - 6 * u.norm)) ∨
      (tc = 21 ∧ 13 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 7 * (|2 * u.dot v| - 7 * u.norm)) ∨
      (tc = 21 ∧ 15 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 8 * (|2 * u.dot v| - 8 * u.norm)) ∨
      (tc = 22 ∧ 17 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 9 * (|2 * u.dot v| - 9 * u.norm)) ∨
      (tc = 26 ∧ 91 * u.norm ≤ v.norm)) :
    R ^ tc * baseR ≤ 812 * (v.norm : ℚ) := by
  rcases hterm with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · have hv : (5 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (5 : Int) ≤ v.norm by omega)
    have hR : R ^ 8 * baseR ≤ 812 * 5 := by unfold R baseR; norm_num
    linarith
  · have hv : (7 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (7 : Int) ≤ v.norm by omega)
    have hR : R ^ 12 * baseR ≤ 812 * 7 := by unfold R baseR; norm_num
    linarith
  · have hv : (7 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (7 : Int) ≤ v.norm by omega)
    have hR : R ^ 11 * baseR ≤ 812 * 7 := by unfold R baseR; norm_num
    linarith
  · have hv : (10 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (10 : Int) ≤ v.norm by omega)
    have hR : R ^ 13 * baseR ≤ 812 * 10 := by unfold R baseR; norm_num
    linarith
  · have hv : (13 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (13 : Int) ≤ v.norm by omega)
    have hR : R ^ 16 * baseR ≤ 812 * 13 := by unfold R baseR; norm_num
    linarith
  · have hv : (21 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (21 : Int) ≤ v.norm by omega)
    have hR : R ^ 17 * baseR ≤ 812 * 21 := by unfold R baseR; norm_num
    linarith
  · have hv : (31 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (31 : Int) ≤ v.norm by omega)
    have hR : R ^ 17 * baseR ≤ 812 * 31 := by unfold R baseR; norm_num
    linarith
  · have hv : (43 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (43 : Int) ≤ v.norm by omega)
    have hR : R ^ 21 * baseR ≤ 812 * 43 := by unfold R baseR; norm_num
    linarith
  · have hv : (57 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (57 : Int) ≤ v.norm by omega)
    have hR : R ^ 21 * baseR ≤ 812 * 57 := by unfold R baseR; norm_num
    linarith
  · have hv : (73 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (73 : Int) ≤ v.norm by omega)
    have hR : R ^ 22 * baseR ≤ 812 * 73 := by unfold R baseR; norm_num
    linarith
  · have hv : (91 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (91 : Int) ≤ v.norm by omega)
    have hR : R ^ 26 * baseR ≤ 812 * 91 := by unfold R baseR; norm_num
    linarith

/-- Every main step satisfies BOTH `R ^ cnat * (812 * u.norm) ≤ phiB u v` AND `R ^ (cnat + 5) * baseR ≤ phiB u v`! -/
private lemma phi_step_term_bounds {u v : Vec2} {sgn q : Int} {cnat : Nat}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hnu : 2 ≤ u.norm) (hv'_pos : 1 ≤ (v.subMul (sgn * q) u).norm)
    (hd2'_le : |2 * u.dot (v.subMul (sgn * q) u)| ≤ u.norm)
    (ssame : Int) (hsame_eq : ssame = 1 ∨ ssame = -1)
    (hd2'_sign : sgn * (2 * u.dot (v.subMul (sgn * q) u)) = ssame * |2 * u.dot (v.subMul (sgn * q) u)|)
    (hq2_dpos : q = 2 → 1 ≤ |2 * u.dot (v.subMul (sgn * q) u)|)
    (hcond : MainCond q ssame cnat)
    (hd2_bucket :
      (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
      (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
      (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|)) :
    R ^ cnat * (812 * (u.norm : ℚ)) ≤ phiB u v ∧ R ^ (cnat + 5) * baseR ≤ phiB u v := by
  set v' := v.subMul (sgn * q) u
  set D := |2 * u.dot v'|
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := by
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩ <;> omega
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * D := by
    have h1 : v'.norm = v.norm - (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) :=
      Vec2.norm_subMul u v (sgn * q)
    have h2 : 2 * u.dot v' = 2 * u.dot v - 2 * (sgn * q) * u.norm :=
      d2_subMul u v (sgn * q)
    have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) =
        q^2 * u.norm + q * (sgn * (2 * u.dot v')) := by
      rcases hsgn with rfl | rfl <;> (rw [h2]; ring)
    rw [hd2'_sign] at h3; linarith
  have hd2_v : |2 * u.dot v| = 2 * q * u.norm + ssame * D := by
    have h2 : sgn * (2 * u.dot v) = 2 * q * u.norm + ssame * D := by
      have hsub : 2 * u.dot v' = 2 * u.dot v - 2 * (sgn * q) * u.norm := d2_subMul u v (sgn * q)
      rcases hsgn with rfl | rfl <;> linarith [hd2'_sign]
    have hpos : 0 ≤ 2 * q * u.norm + ssame * D := by
      rcases hsame_eq with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have h3 : |2 * u.dot v| = |sgn * (2 * u.dot v)| := by rw [abs_mul sgn, hsgn_abs, one_mul]
    rw [h3, h2, abs_of_nonneg hpos]
  have hN : (2 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
  have hy1 : (1 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast hv'_pos
  have hD0 : (0 : ℚ) ≤ (D : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
  have hDle : (D : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
  rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨hq10, rfl, rfl⟩ | ⟨hq10, rfl, rfl⟩
  · have hph : phiB u v = phi1 u v := by unfold phiB; rw [if_pos (hd2_bucket.1 rfl)]
    rw [hph]; unfold phi1; rw [hnv, hd2_v]; push_cast
    have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hq2_dpos rfl
    have hR1 : R ^ 11 * 812 ≤ 3636 := by unfold R; norm_num
    have hR2 : R ^ 16 * baseR ≤ 3636 * 2 + 1000 + 1975 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 11 * (812 * (u.norm : ℚ)) = (R ^ 11 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h3 := hd2_bucket.2.1 rfl
    have hph : phiB u v = phi2 u v := by unfold phiB; rw [if_neg (by omega), if_pos h3.2]
    rw [hph]; unfold phi2; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 14 * 812 ≤ 5881 := by unfold R; norm_num
    have hR2 : R ^ 19 * baseR ≤ 5881 * 2 + 1053 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 14 * (812 * (u.norm : ℚ)) = (R ^ 14 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h3 := hd2_bucket.2.1 rfl
    have hph : phiB u v = phi2 u v := by unfold phiB; rw [if_neg (by omega), if_pos h3.2]
    rw [hph]; unfold phi2; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 17 * 812 ≤ 9010 := by unfold R; norm_num
    have hR2 : R ^ 22 * baseR ≤ 9010 * 2 + 1053 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 17 * (812 * (u.norm : ℚ)) = (R ^ 17 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 19 * 812 ≤ 12207 := by unfold R; norm_num
    have hR2 : R ^ 24 * baseR ≤ 12207 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 19 * (812 * (u.norm : ℚ)) = (R ^ 19 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 21 * 812 ≤ 16183 := by unfold R; norm_num
    have hR2 : R ^ 26 * baseR ≤ 16183 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 21 * (812 * (u.norm : ℚ)) = (R ^ 21 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 21 * 812 ≤ 20159 := by unfold R; norm_num
    have hR2 : R ^ 26 * baseR ≤ 20159 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 21 * (812 * (u.norm : ℚ)) = (R ^ 21 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 23 * 812 ≤ 24773 := by unfold R; norm_num
    have hR2 : R ^ 28 * baseR ≤ 24773 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 23 * (812 * (u.norm : ℚ)) = (R ^ 23 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 22 * 812 ≤ 34639 := by unfold R; norm_num
    have hR2 : R ^ 27 * baseR ≤ 34639 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 22 * (812 * (u.norm : ℚ)) = (R ^ 22 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 24 * 812 ≤ 29387 := by unfold R; norm_num
    have hR2 : R ^ 29 * baseR ≤ 29387 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 24 * (812 * (u.norm : ℚ)) = (R ^ 24 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 25 * 812 ≤ 39891 := by unfold R; norm_num
    have hR2 : R ^ 30 * baseR ≤ 39891 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 25 * (812 * (u.norm : ℚ)) = (R ^ 25 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 27 * 812 ≤ 45781 := by unfold R; norm_num
    have hR2 : R ^ 32 * baseR ≤ 45781 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 27 * (812 * (u.norm : ℚ)) = (R ^ 27 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 24 * 812 ≤ 51671 := by unfold R; norm_num
    have hR2 : R ^ 29 * baseR ≤ 51671 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 24 * (812 * (u.norm : ℚ)) = (R ^ 24 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 26 * 812 ≤ 58199 := by unfold R; norm_num
    have hR2 : R ^ 31 * baseR ≤ 58199 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 26 * (812 * (u.norm : ℚ)) = (R ^ 26 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 26 * 812 ≤ 64727 := by unfold R; norm_num
    have hR2 : R ^ 31 * baseR ≤ 64727 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 26 * (812 * (u.norm : ℚ)) = (R ^ 26 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hR1 : R ^ 28 * 812 ≤ 71893 := by unfold R; norm_num
    have hR2 : R ^ 33 * baseR ≤ 71893 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 28 * (812 * (u.norm : ℚ)) = (R ^ 28 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hqq : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq10
    have hmono : (0 : ℚ) ≤ ((q : ℚ) - 10) * ((638 * ((q : ℚ) + 10) + 2848) * (u.norm : ℚ) + 638 * (-1 : ℚ) * (D : ℚ)) := mul_nonneg (by linarith) (by nlinarith)
    have hR1 : R ^ 31 * 812 ≤ 79059 := by unfold R; norm_num
    have hR2 : R ^ 36 * baseR ≤ 79059 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 31 * (812 * (u.norm : ℚ)) = (R ^ 31 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith
  · have h4 := hd2_bucket.2.2 (by omega)
    have hph : phiB u v = phi3 u v := by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
    rw [hph]; unfold phi3; rw [hnv, hd2_v]; push_cast
    have hqq : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq10
    have hmono : (0 : ℚ) ≤ ((q : ℚ) - 10) * ((638 * ((q : ℚ) + 10) + 2848) * (u.norm : ℚ) + 638 * (1 : ℚ) * (D : ℚ)) := mul_nonneg (by linarith) (by nlinarith)
    have hR1 : R ^ 33 * 812 ≤ 86863 := by unfold R; norm_num
    have hR2 : R ^ 38 * baseR ≤ 86863 * 2 + 638 := by unfold R baseR; norm_num
    constructor
    · have : R ^ 33 * (812 * (u.norm : ℚ)) = (R ^ 33 * 812) * (u.norm : ℚ) := by ring
      rw [this]; nlinarith
    · linarith

/-- Single induction-step combinator for `loop_run`: lifts `LoopBudget c_rem v' u` to `LoopBudget (cnat + c_rem) u v`! -/
theorem step_loop_budget {u v : Vec2} {sgn q : Int} {cnat c_rem : Nat}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hnu : 1 ≤ u.norm) (hv'_pos : 1 ≤ (v.subMul (sgn * q) u).norm)
    (hv'_lt : (v.subMul (sgn * q) u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul (sgn * q) u)| ≤ u.norm)
    (ssame : Int) (hsame_eq : ssame = 1 ∨ ssame = -1)
    (hd2'_sign : sgn * (2 * u.dot (v.subMul (sgn * q) u)) = ssame * |2 * u.dot (v.subMul (sgn * q) u)|)
    (hq2_dpos : q = 2 → 1 ≤ |2 * u.dot (v.subMul (sgn * q) u)|)
    (hcond : MainCond q ssame cnat)
    (hd2_bucket :
      (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
      (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
      (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|))
    (hnb_cur : NontermBucket u v)
    (hbud : LoopBudget c_rem (v.subMul (sgn * q) u) u) :
    LoopBudget (cnat + c_rem) u v := by
  have hnu2 : 2 ≤ u.norm := by omega
  have hd2'_comm : |2 * (v.subMul (sgn * q) u).dot u| ≤ u.norm := by
    rw [Vec2.dot_comm]; exact hd2'_le
  -- We always land in the last (nonterminal) disjunct of LoopBudget!
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hnb_cur⟩)))))))))))
  rcases hbud with ⟨rfl, _⟩ | h8 | h12 | h11 | h13 | h16 | h17a | h17b | h21a | h21b | h22 | h26 | ⟨hphi, hnb_next⟩
  · exact (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).2
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inl h8)
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inl h12))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inl h11)))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inl h13))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16)))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17a))))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17b)))))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21a))))))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21b)))))))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))))))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_812 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h26))))))))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have hstep := phi_step_vec hsgn hnu hv'_lt hd2'_le ssame hsame_eq hd2'_sign hcond hd2_bucket hnb_next
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hphi (pow_nonneg (le_of_lt R_pos) cnat)) hstep

private lemma r0_step_1_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 0 * nextPhi ≤ 720 * (1 * N + y + 1 * D) := by
  have hR : R ^ 0 ≤ (1 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (23 / 100 : ℚ)
    linarith

private lemma r0_step_2_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 4 * nextPhi ≤ 720 * (4 * N + y + -2 * D) := by
  have hR : R ^ 4 ≤ (1078 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (1 : ℚ)
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma r0_step_2_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 6 * nextPhi ≤ 720 * (4 * N + y + 2 * D) := by
  have hR : R ^ 6 ≤ (22653 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_3_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 10 * nextPhi ≤ 720 * (9 * N + y + -3 * D) := by
  have hR : R ^ 10 ≤ (39071 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma r0_step_3_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 13 * nextPhi ≤ 720 * (9 * N + y + 3 * D) := by
  have hR : R ^ 13 ≤ (14701 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (191 / 500 : ℚ)
    linarith

private lemma r0_step_4_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 15 * nextPhi ≤ 720 * (16 * N + y + -4 * D) := by
  have hR : R ^ 15 ≤ (19307 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (4 / 7 : ℚ)
    linarith

private lemma r0_step_4_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 17 * nextPhi ≤ 720 * (16 * N + y + 4 * D) := by
  have hR : R ^ 17 ≤ (6339 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (83 / 200 : ℚ)
    linarith

private lemma r0_step_5_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 17 * nextPhi ≤ 720 * (25 * N + y + -5 * D) := by
  have hR : R ^ 17 ≤ (6339 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_5_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 19 * nextPhi ≤ 720 * (25 * N + y + 5 * D) := by
  have hR : R ^ 19 ≤ (66601 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_6_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 18 * nextPhi ≤ 720 * (36 * N + y + 6 * D) := by
  have hR : R ^ 18 ≤ (14529 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_6_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 20 * nextPhi ≤ 720 * (36 * N + y + -6 * D) := by
  have hR : R ^ 20 ≤ (152649 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_7_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 21 * nextPhi ≤ 720 * (49 * N + y + -7 * D) := by
  have hR : R ^ 21 ≤ (21867 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_7_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * nextPhi ≤ 720 * (49 * N + y + 7 * D) := by
  have hR : R ^ 23 ≤ (114873 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_8_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 20 * nextPhi ≤ 720 * (64 * N + y + -8 * D) := by
  have hR : R ^ 20 ≤ (152649 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_8_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * nextPhi ≤ 720 * (64 * N + y + 8 * D) := by
  have hR : R ^ 22 ≤ (50119 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_9_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * nextPhi ≤ 720 * (81 * N + y + -9 * D) := by
  have hR : R ^ 22 ≤ (50119 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_9_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 24 * nextPhi ≤ 720 * (81 * N + y + 9 * D) := by
  have hR : R ^ 24 ≤ (32911 / 1250 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_10_m {q : Int} (hq : 10 ≤ q) {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 27 * nextPhi ≤ 720 * ((q : ℚ)^2 * N + y + (q : ℚ) * (-1 : ℚ) * D) := by
  have hqq : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hmono : 720 * (100 * N + y + 10 * (-1 : ℚ) * D) ≤
      720 * ((q : ℚ)^2 * N + y + (q : ℚ) * (-1 : ℚ) * D) := by
    have h1 : (0 : ℚ) ≤ ((q : ℚ) - 10) * (((q : ℚ) + 10) * N + (-1 : ℚ) * D) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  suffices h10 : R ^ 27 * nextPhi ≤ 720 * (100 * N + y + 10 * (-1 : ℚ) * D) by linarith
  have hR : R ^ 27 ≤ (79253 / 2000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_10_p {q : Int} (hq : 10 ≤ q) {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1000 * N - 264 * y - 25 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1053 * N - 287 * y - 30 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 638 * N - 5417 * y + 1424 * D ∧ 7 * y ≤ D)) :
    R ^ 29 * nextPhi ≤ 720 * ((q : ℚ)^2 * N + y + (q : ℚ) * (1 : ℚ) * D) := by
  have hqq : (10 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hmono : 720 * (100 * N + y + 10 * (1 : ℚ) * D) ≤
      720 * ((q : ℚ)^2 * N + y + (q : ℚ) * (1 : ℚ) * D) := by
    have h1 : (0 : ℚ) ≤ ((q : ℚ) - 10) * (((q : ℚ) + 10) * N + (1 : ℚ) * D) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  suffices h10 : R ^ 29 * nextPhi ≤ 720 * (100 * N + y + 10 * (1 : ℚ) * D) by linarith
  have hR : R ^ 29 ≤ (26021 / 500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1000 * N + (-264) * y + (-25) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1053 * N + (-287) * y + (-30) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 638 * N + (-5417) * y + (1424) * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma pow_176_bound : (720 : ℚ) * (2 * 131071 ^ 2) < baseR * R ^ 176 := by
  unfold baseR R; norm_num

/-- Master `R0` cycle bound: given `R0Cond q ssame c0` and `LoopBudget c_loop (v.subMul (sgn*q) u) u`
with `v.norm ≤ 2 * 131071^2`, the combined `R0 + Loop` cycles satisfy `c0 + c_loop ≤ 183`!! -/
theorem r0_total_le_183 {u v : Vec2} {sgn q : Int} {c0 c_loop : Nat}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hnu : 1 ≤ u.norm) (hv_max : v.norm ≤ 2 * 131071 ^ 2)
    (hd2'_le : |2 * u.dot (v.subMul (sgn * q) u)| ≤ u.norm)
    (ssame : Int) (hd2'_sign : sgn * (2 * u.dot (v.subMul (sgn * q) u)) = ssame * |2 * u.dot (v.subMul (sgn * q) u)|)
    (hcond : R0Cond q ssame c0)
    (hbud : LoopBudget c_loop (v.subMul (sgn * q) u) u) :
    c0 + c_loop ≤ 183 := by
  have hc0_le : c0 ≤ 37 := by
    rcases hcond with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  have hc0_ge8 : 8 ≤ c0 := by
    rcases hcond with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  rcases hbud with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hphi, hnb⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · -- Nonterminal after R0: prove R ^ (c0 - 8 + c_loop) * baseR ≤ 720 * v.norm < baseR * R ^ 176!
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
      rw [hd2'_sign] at h3; linarith
    have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
    have hCS_int : D ^ 2 ≤ 4 * u.norm * v'.norm := by
      have h1 : (u.dot v') ^ 2 ≤ u.norm * v'.norm := by
        unfold Vec2.dot Vec2.norm; nlinarith [sq_nonneg (u.x * v'.y - u.y * v'.x)]
      have h2 : D ^ 2 = 4 * (u.dot v') ^ 2 := by dsimp only [D]; rw [sq_abs]; ring
      linarith
    have hN : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
    have hy0 : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
    have hD0 : (0 : ℚ) ≤ (D : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
    have hDle : (D : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
    have hCS : (D : ℚ) ^ 2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := by exact_mod_cast hCS_int
    have hbk :
        (phiB v' u = 1000 * (u.norm : ℚ) - 264 * (v'.norm : ℚ) - 25 * (D : ℚ) ∧
          4 * (v'.norm : ℚ) ≤ (D : ℚ) ∧ (D : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * (D : ℚ) - 3 * (v'.norm : ℚ)) ∨
        (phiB v' u = 1053 * (u.norm : ℚ) - 287 * (v'.norm : ℚ) - 30 * (D : ℚ) ∧
          5 * (v'.norm : ℚ) ≤ (D : ℚ) ∧ (D : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * (D : ℚ) - 8 * (v'.norm : ℚ)) ∨
        (phiB v' u = 638 * (u.norm : ℚ) - 5417 * (v'.norm : ℚ) + 1424 * (D : ℚ) ∧
          7 * (v'.norm : ℚ) ≤ (D : ℚ)) := by
      unfold NontermBucket at hnb
      rcases hnb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h1
      · left
        have hph : phiB v' u = phi1 v' u := by unfold phiB; rw [if_pos h2]
        rw [hph]; unfold phi1; rw [hcomm] at h1 h2 h3 ⊢
        exact ⟨rfl, by exact_mod_cast le_of_lt h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩
      · right; left
        have hph : phiB v' u = phi2 v' u := by unfold phiB; rw [if_neg (by omega), if_pos h2]
        rw [hph]; unfold phi2; rw [hcomm] at h1 h2 h3 ⊢
        exact ⟨rfl, by exact_mod_cast h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩
      · right; right
        have hph : phiB v' u = phi3 v' u := by have := v'.norm_nonneg; unfold phiB; rw [if_neg (by omega), if_neg (by omega)]
        rw [hph]; unfold phi3; rw [hcomm] at h1 ⊢
        exact ⟨rfl, by exact_mod_cast h1⟩
    have hr0 : R ^ (c0 - 8) * phiB v' u ≤ 720 * (v.norm : ℚ) := by
      rw [hnv]; push_cast
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq10, rfl, rfl⟩ | ⟨hq10, rfl, rfl⟩
      · have h := r0_step_1_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_2_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_2_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_3_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_3_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_4_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_4_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_5_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_5_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_6_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_6_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_7_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_7_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_8_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_8_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_9_m hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_9_p hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_10_m hq10 hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
      · have h := r0_step_10_p hq10 hN hy0 hD0 hDle hCS hbk; norm_num at *; linarith
    have hchain : R ^ (c0 - 8 + c_loop) * baseR ≤ 720 * (v.norm : ℚ) := by
      rw [pow_add, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hphi (pow_nonneg (le_of_lt R_pos) (c0 - 8))) hr0
    have hv_q : (v.norm : ℚ) ≤ 2 * 131071 ^ 2 := by exact_mod_cast hv_max
    have hlt : R ^ (c0 - 8 + c_loop) * baseR < R ^ 176 * baseR := by
      have hb := pow_176_bound
      linarith
    have hpow_lt : R ^ (c0 - 8 + c_loop) < R ^ 176 := by
      nlinarith [baseR_pos]
    by_contra hge
    have h176 : 176 ≤ c0 - 8 + c_loop := by omega
    have hle : R ^ 176 ≤ R ^ (c0 - 8 + c_loop) := pow_le_pow_right₀ R_ge_one h176
    linarith

end HermiteSVP.Fast219
