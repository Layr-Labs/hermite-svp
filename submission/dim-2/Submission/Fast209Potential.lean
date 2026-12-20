import Submission.Gauss

namespace HermiteSVP.Fast209

open HermiteSVP.Gauss35

def R : ℚ := 579 / 500
def baseR : ℚ := 1000
def M_init : ℚ := 1060
def M_term : ℚ := 1060

lemma R_pos : (0 : ℚ) < R := by unfold R; norm_num
lemma R_ge_one : (1 : ℚ) ≤ R := by unfold R; norm_num
lemma baseR_pos : (0 : ℚ) < baseR := by unfold baseR; norm_num

/-- 3-bucket linear potential on `(u, v)` (`u` shorter, `v` longer, `|2*u·v| ≤ v.norm`). -/
def phi1 (u v : Vec2) : ℚ := 1509 * (v.norm : ℚ) - 500 * (u.norm : ℚ) - 223 * ((|2 * u.dot v| : Int) : ℚ)
def phi2 (u v : Vec2) : ℚ := 1415 * (v.norm : ℚ) + 74 * (u.norm : ℚ) - 206 * ((|2 * u.dot v| : Int) : ℚ)
def phi3 (u v : Vec2) : ℚ := 977 * (v.norm : ℚ) - 11528 * (u.norm : ℚ) + 2020 * ((|2 * u.dot v| : Int) : ℚ)

def phiB (u v : Vec2) : ℚ :=
  if |2 * u.dot v| < 5 * u.norm then phi1 u v
  else if |2 * u.dot v| < 7 * u.norm then phi2 u v
  else phi3 u v

/-- Nonterminal bucket predicate on `(u, v)`. -/
def NontermBucket (u v : Vec2) : Prop :=
  (4 * u.norm < |2 * u.dot v| ∧ |2 * u.dot v| < 5 * u.norm ∧ v.norm < 2 * |2 * u.dot v| - 3 * u.norm) ∨
  (5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm ∧ v.norm < 3 * |2 * u.dot v| - 8 * u.norm) ∨
  (7 * u.norm ≤ |2 * u.dot v|)

/-- Exact loop cycle budget postcondition: either terminal exit or nonterminal with `phiB`. -/
def LoopBudget (c : Nat) (u v : Vec2) : Prop :=
  (c = 6 ∧ |2 * u.dot v| < 5 * u.norm) ∨
  (c = 10 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
  (c = 14 ∧ 2 ≤ u.norm ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 16 ∧ 6 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 13 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
  (c = 14 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
  (c = 17 ∧ 11 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 6 * (|2 * u.dot v| - 6 * u.norm)) ∨
  (c = 20 ∧ 13 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 7 * (|2 * u.dot v| - 7 * u.norm)) ∨
  (c = 20 ∧ 15 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 8 * (|2 * u.dot v| - 8 * u.norm)) ∨
  (c = 23 ∧ 17 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 9 * (|2 * u.dot v| - 9 * u.norm)) ∨
  (c = 23 ∧ 19 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 10 * (|2 * u.dot v| - 10 * u.norm)) ∨
  (c = 25 ∧ 21 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 11 * (|2 * u.dot v| - 11 * u.norm)) ∨
  (c = 26 ∧ 23 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 12 * (|2 * u.dot v| - 12 * u.norm)) ∨
  (c = 27 ∧ 25 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 13 * (|2 * u.dot v| - 13 * u.norm)) ∨
  (c = 32 ∧ 27 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 14 * (|2 * u.dot v| - 14 * u.norm)) ∨
  (c = 29 ∧ 197 * u.norm ≤ v.norm) ∨
  (R ^ c * baseR ≤ phiB u v ∧ NontermBucket u v)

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

theorem roundPos_div14_case {d2 nu : Int} (hd2 : 28 * nu ≤ d2) (heven : 2 ∣ d2) (hnu : 0 < nu) :
    (roundPos d2 nu = 14 ∧ 0 ≤ d2 - 2 * 14 * nu) ∨ 15 ≤ roundPos d2 nu := by
  have h14 : 14 ≤ roundPos d2 nu := roundPos_ge (by omega) heven hnu
  by_cases h15 : 15 ≤ roundPos d2 nu
  · exact Or.inr h15
  · exact Or.inl ⟨by omega, by omega⟩

theorem norm_subMul_d2 (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - q * (2 * u.dot v - q * u.norm) :=
  Vec2.norm_subMul u v q

theorem norm_subMul_pos (u v : Vec2) (q : Int) :
    (v.subMul (-q) u).norm = v.norm - q * (-(2 * u.dot v) - q * u.norm) := by
  rw [Vec2.norm_subMul]; ring

theorem d2_subMul (u v : Vec2) (q : Int) :
    2 * u.dot (v.subMul q u) = 2 * u.dot v - 2 * q * u.norm := by
  rw [Vec2.dot_subMul]; ring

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

theorem q2_exitU_reduced (u v : Vec2) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1)
    (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hd2_pos : 0 ≤ sgn * (2 * u.dot v))
    (hd2_lt5 : sgn * (2 * u.dot v) < 5 * u.norm)
    (hge : u.norm ≤ (v.subMul (sgn * 2) u).norm) :
    ∃ v', u.det v' = u.det v ∧ u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm := by
  have habs : |2 * u.dot v| = sgn * (2 * u.dot v) := by
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hd2_pos ⊢; exact abs_of_nonneg hd2_pos
    · simp only [neg_mul, one_mul] at hd2_pos ⊢; exact abs_of_nonpos (by linarith)
  by_cases h3 : |2 * u.dot v| ≤ 3 * u.norm
  · exact early_exit_reduced u v hnu hlt hd2_nv h3
  · refine ⟨v.subMul (sgn * 2) u, Vec2.det_subMul u v (sgn * 2), hge, ?_⟩
    rw [d2_subMul, abs_le]
    rcases hsgn with rfl | rfl <;> (simp only [one_mul, neg_mul] at hd2_pos hd2_lt5 habs ⊢; constructor <;> linarith)

theorem r0_q1_sign_exit (u v : Vec2) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1)
    (hle : u.norm ≤ v.norm)
    (hd2_gt : u.norm < sgn * (2 * u.dot v))
    (hd2'_le0 : sgn * (2 * u.dot (v.subMul sgn u)) ≤ 0) :
    |2 * u.dot (v.subMul sgn u)| ≤ (v.subMul sgn u).norm := by
  set v' := v.subMul sgn u
  have hnv_id : v.norm = u.norm + v'.norm + sgn * (2 * u.dot v') := by
    rcases hsgn with rfl | rfl
    · have h1 := Vec2.norm_subMul u v 1; have h2 := d2_subMul u v 1; dsimp only [v']; linarith
    · have h1 := Vec2.norm_subMul u v (-1); have h2 := d2_subMul u v (-1); dsimp only [v']; linarith
  have habs_v' : |2 * u.dot v'| = -(sgn * (2 * u.dot v')) := by
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hd2'_le0 ⊢; exact abs_of_nonpos hd2'_le0
    · simp only [neg_mul, one_mul] at hd2'_le0 ⊢; rw [abs_of_nonneg (by linarith)]; ring
  linarith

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

private lemma cs_q (u v : Vec2) : (((|2 * u.dot v| : Int) : ℚ)) ^ 2 ≤ 4 * (u.norm : ℚ) * (v.norm : ℚ) := by
  have h1 : (2 * u.dot v) ^ 2 ≤ 4 * u.norm * v.norm := by
    unfold Vec2.dot Vec2.norm; nlinarith [sq_nonneg (u.x * v.y - u.y * v.x)]
  have h2 : (|2 * u.dot v|) ^ 2 = (2 * u.dot v) ^ 2 := sq_abs _
  have h3 : (|2 * u.dot v|) ^ 2 ≤ 4 * u.norm * v.norm := by linarith
  exact_mod_cast h3

def MainCond (q sgn : Int) (cnat : Nat) : Prop :=
  (q = 2 ∧ sgn = 1 ∧ cnat = 9) ∨
  (q = 3 ∧ sgn = -1 ∧ cnat = 13) ∨
  (q = 3 ∧ sgn = 1 ∧ cnat = 15) ∨
  (q = 4 ∧ sgn = -1 ∧ cnat = 17) ∨
  (q = 4 ∧ sgn = 1 ∧ cnat = 19) ∨
  (q = 5 ∧ sgn = -1 ∧ cnat = 19) ∨
  (q = 5 ∧ sgn = 1 ∧ cnat = 21) ∨
  (q = 6 ∧ sgn = -1 ∧ cnat = 23) ∨
  (q = 6 ∧ sgn = 1 ∧ cnat = 21) ∨
  (q = 7 ∧ sgn = -1 ∧ cnat = 26) ∨
  (q = 7 ∧ sgn = 1 ∧ cnat = 26) ∨
  (q = 8 ∧ sgn = -1 ∧ cnat = 23) ∨
  (q = 8 ∧ sgn = 1 ∧ cnat = 25) ∨
  (q = 9 ∧ sgn = -1 ∧ cnat = 29) ∨
  (q = 9 ∧ sgn = 1 ∧ cnat = 29) ∨
  (q = 10 ∧ sgn = -1 ∧ cnat = 29) ∨
  (q = 10 ∧ sgn = 1 ∧ cnat = 27) ∨
  (q = 11 ∧ sgn = -1 ∧ cnat = 32) ∨
  (q = 11 ∧ sgn = 1 ∧ cnat = 32) ∨
  (q = 12 ∧ sgn = -1 ∧ cnat = 31) ∨
  (q = 12 ∧ sgn = 1 ∧ cnat = 33) ∨
  (q = 13 ∧ sgn = -1 ∧ cnat = 33) ∨
  (q = 13 ∧ sgn = 1 ∧ cnat = 33) ∨
  (q = 14 ∧ sgn = -1 ∧ cnat = 31) ∨
  (q = 14 ∧ sgn = 1 ∧ cnat = 35) ∨
  (15 ≤ q ∧ sgn = -1 ∧ cnat = 35) ∨
  (15 ≤ q ∧ sgn = 1 ∧ cnat = 35)

def R0Cond (q sgn : Int) (c0 : Nat) : Prop :=
  (q = 1 ∧ sgn = 1 ∧ c0 = 8) ∨
  (q = 2 ∧ sgn = -1 ∧ c0 = 12) ∨
  (q = 2 ∧ sgn = 1 ∧ c0 = 14) ∨
  (q = 3 ∧ sgn = -1 ∧ c0 = 16) ∨
  (q = 3 ∧ sgn = 1 ∧ c0 = 19) ∨
  (q = 4 ∧ sgn = -1 ∧ c0 = 21) ∨
  (q = 4 ∧ sgn = 1 ∧ c0 = 23) ∨
  (q = 5 ∧ sgn = -1 ∧ c0 = 23) ∨
  (q = 5 ∧ sgn = 1 ∧ c0 = 25) ∨
  (q = 6 ∧ sgn = -1 ∧ c0 = 27) ∨
  (q = 6 ∧ sgn = 1 ∧ c0 = 25) ∨
  (q = 7 ∧ sgn = -1 ∧ c0 = 30) ∨
  (q = 7 ∧ sgn = 1 ∧ c0 = 30) ∨
  (q = 8 ∧ sgn = -1 ∧ c0 = 27) ∨
  (q = 8 ∧ sgn = 1 ∧ c0 = 29) ∨
  (q = 9 ∧ sgn = -1 ∧ c0 = 33) ∨
  (q = 9 ∧ sgn = 1 ∧ c0 = 33) ∨
  (q = 10 ∧ sgn = -1 ∧ c0 = 33) ∨
  (q = 10 ∧ sgn = 1 ∧ c0 = 31) ∨
  (q = 11 ∧ sgn = -1 ∧ c0 = 36) ∨
  (q = 11 ∧ sgn = 1 ∧ c0 = 36) ∨
  (q = 12 ∧ sgn = -1 ∧ c0 = 35) ∨
  (q = 12 ∧ sgn = 1 ∧ c0 = 37) ∨
  (q = 13 ∧ sgn = -1 ∧ c0 = 37) ∨
  (q = 13 ∧ sgn = 1 ∧ c0 = 37) ∨
  (q = 14 ∧ sgn = -1 ∧ c0 = 35) ∨
  (q = 14 ∧ sgn = 1 ∧ c0 = 39) ∨
  (15 ≤ q ∧ sgn = -1 ∧ c0 = 39) ∨
  (15 ≤ q ∧ sgn = 1 ∧ c0 = 39)

private lemma main_step_2_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 9 * nextPhi ≤ 1509 * (4 * N + y + 2 * D) + (-500) * N + (-223) * (4 * N + 1 * D) := by
  have hR : R ^ 9 ≤ (9361 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (159 / 1000 : ℚ)
    linarith

private lemma main_step_3_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 13 * nextPhi ≤ 1415 * (9 * N + y + -3 * D) + (74) * N + (-206) * (6 * N + -1 * D) := by
  have hR : R ^ 13 ≤ (67331 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (1 : ℚ)
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (309 / 1000 : ℚ)
    linarith

private lemma main_step_3_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 15 * nextPhi ≤ 1415 * (9 * N + y + 3 * D) + (74) * N + (-206) * (6 * N + 1 * D) := by
  have hR : R ^ 15 ≤ (5643 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (221 / 1000 : ℚ)
    linarith

private lemma main_step_4_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 17 * nextPhi ≤ 977 * (16 * N + y + -4 * D) + (-11528) * N + (2020) * (8 * N + -1 * D) := by
  have hR : R ^ 17 ≤ (121073 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (303 / 1000 : ℚ)
    linarith

private lemma main_step_4_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 19 * nextPhi ≤ 977 * (16 * N + y + 4 * D) + (-11528) * N + (2020) * (8 * N + 1 * D) := by
  have hR : R ^ 19 ≤ (81177 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (267 / 1000 : ℚ)
    linarith

private lemma main_step_5_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 19 * nextPhi ≤ 977 * (25 * N + y + -5 * D) + (-11528) * N + (2020) * (10 * N + -1 * D) := by
  have hR : R ^ 19 ≤ (81177 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (113 / 1000 : ℚ)
    linarith

private lemma main_step_5_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 21 * nextPhi ≤ 977 * (25 * N + y + 5 * D) + (-11528) * N + (2020) * (10 * N + 1 * D) := by
  have hR : R ^ 21 ≤ (217711 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (151 / 1000 : ℚ)
    linarith

private lemma main_step_6_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * nextPhi ≤ 977 * (36 * N + y + -6 * D) + (-11528) * N + (2020) * (12 * N + -1 * D) := by
  have hR : R ^ 23 ≤ (291943 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (251 / 1000 : ℚ)
    linarith

private lemma main_step_6_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 21 * nextPhi ≤ 977 * (36 * N + y + 6 * D) + (-11528) * N + (2020) * (12 * N + 1 * D) := by
  have hR : R ^ 21 ≤ (217711 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_7_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 26 * nextPhi ≤ 977 * (49 * N + y + -7 * D) + (-11528) * N + (2020) * (14 * N + -1 * D) := by
  have hR : R ^ 26 ≤ (453339 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (73 / 200 : ℚ)
    linarith

private lemma main_step_7_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 26 * nextPhi ≤ 977 * (49 * N + y + 7 * D) + (-11528) * N + (2020) * (14 * N + 1 * D) := by
  have hR : R ^ 26 ≤ (453339 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (9 / 40 : ℚ)
    linarith

private lemma main_step_8_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * nextPhi ≤ 977 * (64 * N + y + -8 * D) + (-11528) * N + (2020) * (16 * N + -1 * D) := by
  have hR : R ^ 23 ≤ (291943 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_8_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 25 * nextPhi ≤ 977 * (64 * N + y + 8 * D) + (-11528) * N + (2020) * (16 * N + 1 * D) := by
  have hR : R ^ 25 ≤ (97871 / 2500 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_9_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 29 * nextPhi ≤ 977 * (81 * N + y + -9 * D) + (-11528) * N + (2020) * (18 * N + -1 * D) := by
  have hR : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (309 / 1000 : ℚ)
    linarith

private lemma main_step_9_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 29 * nextPhi ≤ 977 * (81 * N + y + 9 * D) + (-11528) * N + (2020) * (18 * N + 1 * D) := by
  have hR : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (211 / 1000 : ℚ)
    linarith

private lemma main_step_10_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 29 * nextPhi ≤ 977 * (100 * N + y + -10 * D) + (-11528) * N + (2020) * (20 * N + -1 * D) := by
  have hR : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (151 / 1000 : ℚ)
    linarith

private lemma main_step_10_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 27 * nextPhi ≤ 977 * (100 * N + y + 10 * D) + (-11528) * N + (2020) * (20 * N + 1 * D) := by
  have hR : R ^ 27 ≤ (262483 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_11_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 32 * nextPhi ≤ 977 * (121 * N + y + -11 * D) + (-11528) * N + (2020) * (22 * N + -1 * D) := by
  have hR : R ^ 32 ≤ (68321 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (363 / 1000 : ℚ)
    linarith

private lemma main_step_11_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 32 * nextPhi ≤ 977 * (121 * N + y + 11 * D) + (-11528) * N + (2020) * (22 * N + 1 * D) := by
  have hR : R ^ 32 ≤ (68321 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (273 / 1000 : ℚ)
    linarith

private lemma main_step_12_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 31 * nextPhi ≤ 977 * (144 * N + y + -12 * D) + (-11528) * N + (2020) * (24 * N + -1 * D) := by
  have hR : R ^ 31 ≤ (471993 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (113 / 1000 : ℚ)
    linarith

private lemma main_step_12_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ 977 * (144 * N + y + 12 * D) + (-11528) * N + (2020) * (24 * N + 1 * D) := by
  have hR : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (263 / 1000 : ℚ)
    linarith

private lemma main_step_13_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ 977 * (169 * N + y + -13 * D) + (-11528) * N + (2020) * (26 * N + -1 * D) := by
  have hR : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (213 / 1000 : ℚ)
    linarith

private lemma main_step_13_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ 977 * (169 * N + y + 13 * D) + (-11528) * N + (2020) * (26 * N + 1 * D) := by
  have hR : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (153 / 1000 : ℚ)
    linarith

private lemma main_step_14_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 31 * nextPhi ≤ 977 * (196 * N + y + -14 * D) + (-11528) * N + (2020) * (28 * N + -1 * D) := by
  have hR : R ^ 31 ≤ (471993 / 5000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma main_step_14_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 35 * nextPhi ≤ 977 * (196 * N + y + 14 * D) + (-11528) * N + (2020) * (28 * N + 1 * D) := by
  have hR : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (11 / 40 : ℚ)
    linarith

private lemma main_step_15_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 35 * nextPhi ≤ 977 * (225 * N + y + -15 * D) + (-11528) * N + (2020) * (30 * N + -1 * D) := by
  have hR : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (229 / 1000 : ℚ)
    linarith

private lemma main_step_15_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 35 * nextPhi ≤ 977 * (225 * N + y + 15 * D) + (-11528) * N + (2020) * (30 * N + 1 * D) := by
  have hR : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (177 / 1000 : ℚ)
    linarith

private lemma r0_step_1_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 8 * nextPhi ≤ M_init * R ^ 8 * (1 * N + y + 1 * D) := by
  have hR : R ^ 8 ≤ (6467 / 2000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 1 * N + y + 1 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (149 / 1000 : ℚ)
    linarith

private lemma r0_step_2_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 12 * nextPhi ≤ M_init * R ^ 8 * (4 * N + y + -2 * D) := by
  have hR : R ^ 12 ≤ (3634 / 625 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 4 * N + y + -2 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (149 / 1000 : ℚ)
    linarith

private lemma r0_step_2_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 14 * nextPhi ≤ M_init * R ^ 8 * (4 * N + y + 2 * D) := by
  have hR : R ^ 14 ≤ (77969 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 4 * N + y + 2 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_3_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 16 * nextPhi ≤ M_init * R ^ 8 * (9 * N + y + -3 * D) := by
  have hR : R ^ 16 ≤ (52277 / 5000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 9 * N + y + -3 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_3_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 19 * nextPhi ≤ M_init * R ^ 8 * (9 * N + y + 3 * D) := by
  have hR : R ^ 19 ≤ (81177 / 5000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 9 * N + y + 3 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_4_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 21 * nextPhi ≤ M_init * R ^ 8 * (16 * N + y + -4 * D) := by
  have hR : R ^ 21 ≤ (217711 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 16 * N + y + -4 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_4_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * nextPhi ≤ M_init * R ^ 8 * (16 * N + y + 4 * D) := by
  have hR : R ^ 23 ≤ (291943 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 16 * N + y + 4 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_5_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * nextPhi ≤ M_init * R ^ 8 * (25 * N + y + -5 * D) := by
  have hR : R ^ 23 ≤ (291943 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 25 * N + y + -5 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_5_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 25 * nextPhi ≤ M_init * R ^ 8 * (25 * N + y + 5 * D) := by
  have hR : R ^ 25 ≤ (97871 / 2500 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 25 * N + y + 5 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_6_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 27 * nextPhi ≤ M_init * R ^ 8 * (36 * N + y + -6 * D) := by
  have hR : R ^ 27 ≤ (262483 / 5000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 36 * N + y + -6 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (3 / 1000 : ℚ)
    linarith

private lemma r0_step_6_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 25 * nextPhi ≤ M_init * R ^ 8 * (36 * N + y + 6 * D) := by
  have hR : R ^ 25 ≤ (97871 / 2500 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 36 * N + y + 6 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_7_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 30 * nextPhi ≤ M_init * R ^ 8 * (49 * N + y + -7 * D) := by
  have hR : R ^ 30 ≤ (815187 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 49 * N + y + -7 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (79 / 1000 : ℚ)
    linarith

private lemma r0_step_7_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 30 * nextPhi ≤ M_init * R ^ 8 * (49 * N + y + 7 * D) := by
  have hR : R ^ 30 ≤ (815187 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 49 * N + y + 7 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_8_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 27 * nextPhi ≤ M_init * R ^ 8 * (64 * N + y + -8 * D) := by
  have hR : R ^ 27 ≤ (262483 / 5000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 64 * N + y + -8 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_8_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 29 * nextPhi ≤ M_init * R ^ 8 * (64 * N + y + 8 * D) := by
  have hR : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 64 * N + y + 8 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_9_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ M_init * R ^ 8 * (81 * N + y + -9 * D) := by
  have hR : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 81 * N + y + -9 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (1 / 40 : ℚ)
    linarith

private lemma r0_step_9_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ M_init * R ^ 8 * (81 * N + y + 9 * D) := by
  have hR : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 81 * N + y + 9 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_10_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 33 * nextPhi ≤ M_init * R ^ 8 * (100 * N + y + -10 * D) := by
  have hR : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 100 * N + y + -10 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_10_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 31 * nextPhi ≤ M_init * R ^ 8 * (100 * N + y + 10 * D) := by
  have hR : R ^ 31 ≤ (471993 / 5000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 100 * N + y + 10 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_11_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 36 * nextPhi ≤ M_init * R ^ 8 * (121 * N + y + -11 * D) := by
  have hR : R ^ 36 ≤ (1965659 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 121 * N + y + -11 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    have htan := amgm_tangent (by linarith) hCS (43 / 1000 : ℚ)
    linarith

private lemma r0_step_11_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 36 * nextPhi ≤ M_init * R ^ 8 * (121 * N + y + 11 * D) := by
  have hR : R ^ 36 ≤ (1965659 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 121 * N + y + 11 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_12_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 35 * nextPhi ≤ M_init * R ^ 8 * (144 * N + y + -12 * D) := by
  have hR : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 144 * N + y + -12 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_12_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 37 * nextPhi ≤ M_init * R ^ 8 * (144 * N + y + 12 * D) := by
  have hR : R ^ 37 ≤ (2276233 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 144 * N + y + 12 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_13_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 37 * nextPhi ≤ M_init * R ^ 8 * (169 * N + y + -13 * D) := by
  have hR : R ^ 37 ≤ (2276233 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 169 * N + y + -13 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_13_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 37 * nextPhi ≤ M_init * R ^ 8 * (169 * N + y + 13 * D) := by
  have hR : R ^ 37 ≤ (2276233 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 169 * N + y + 13 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_14_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 35 * nextPhi ≤ M_init * R ^ 8 * (196 * N + y + -14 * D) := by
  have hR : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 196 * N + y + -14 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_14_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 39 * nextPhi ≤ M_init * R ^ 8 * (196 * N + y + 14 * D) := by
  have hR : R ^ 39 ≤ (3052347 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 196 * N + y + 14 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_15_m {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 39 * nextPhi ≤ M_init * R ^ 8 * (225 * N + y + -15 * D) := by
  have hR : R ^ 39 ≤ (3052347 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 225 * N + y + -15 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma r0_step_15_p {N y D : ℚ}
    (hN : 1 ≤ N) (hy0 : 0 ≤ y) (hD0 : 0 ≤ D) (hDle : D ≤ N) (hCS : D ^ 2 ≤ 4 * N * y)
    {nextPhi : ℚ}
    (hbk :
      (nextPhi = 1509 * N - 500 * y - 223 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
      (nextPhi = 1415 * N + 74 * y - 206 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
      (nextPhi = 977 * N - 11528 * y + 2020 * D ∧ 7 * y ≤ D)) :
    R ^ 39 * nextPhi ≤ M_init * R ^ 8 * (225 * N + y + 15 * D) := by
  have hR : R ^ 39 ≤ (3052347 / 10000 : ℚ) := by unfold R; norm_num
  have hMR : (342747 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num
  have hnv_nn : (0 : ℚ) ≤ 225 * N + y + 15 * D := by linarith
  have hMR_mul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1, hb2, hb3⟩ | ⟨rfl, hb1⟩
  · have hpos : (0 : ℚ) ≤ 1509 * N - 500 * y - 223 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 1415 * N + 74 * y - 206 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hD0 hCS hb1
    have hpos : (0 : ℚ) ≤ 977 * N - 11528 * y + 2020 * D := by linarith
    have hmul := mul_le_mul_of_nonneg_right hR hpos
    linarith

private lemma term_le_M_term {c : Nat} {u v : Vec2}
    (hnu : 1 ≤ u.norm) (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (h : (c = 6 ∧ 3 ≤ v.norm) ∨
         (c = 10 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
         (c = 14 ∧ 2 ≤ u.norm ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
         (c = 16 ∧ 6 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
         (c = 13 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
         (c = 14 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
         (c = 17 ∧ 11 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 6 * (|2 * u.dot v| - 6 * u.norm)) ∨
         (c = 20 ∧ 13 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 7 * (|2 * u.dot v| - 7 * u.norm)) ∨
         (c = 20 ∧ 15 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 8 * (|2 * u.dot v| - 8 * u.norm)) ∨
         (c = 23 ∧ 17 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 9 * (|2 * u.dot v| - 9 * u.norm)) ∨
         (c = 23 ∧ 19 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 10 * (|2 * u.dot v| - 10 * u.norm)) ∨
         (c = 25 ∧ 21 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 11 * (|2 * u.dot v| - 11 * u.norm)) ∨
         (c = 26 ∧ 23 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 12 * (|2 * u.dot v| - 12 * u.norm)) ∨
         (c = 27 ∧ 25 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 13 * (|2 * u.dot v| - 13 * u.norm)) ∨
         (c = 32 ∧ 27 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 14 * (|2 * u.dot v| - 14 * u.norm)) ∨
         (c = 29 ∧ 197 * u.norm ≤ v.norm)) :
    R ^ c * baseR ≤ M_term * (v.norm : ℚ) := by
  rcases h with ⟨rfl, hnv⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h5, hge⟩ | ⟨rfl, h6, hge⟩ | ⟨rfl, h7, hge⟩ |
    ⟨rfl, h9, hge⟩ | ⟨rfl, h11, hge⟩ | ⟨rfl, h13, hge⟩ | ⟨rfl, h15, hge⟩ | ⟨rfl, h17, hge⟩ |
    ⟨rfl, h19, hge⟩ | ⟨rfl, h21, hge⟩ | ⟨rfl, h23, hge⟩ | ⟨rfl, h25, hge⟩ | ⟨rfl, h27, hge⟩ | ⟨rfl, h197⟩
  · have hnvq : (3 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 6 * baseR ≤ M_term * 3 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (7 : Int) ≤ v.norm := by omega
    have hnvq : (7 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 10 * baseR ≤ M_term * 7 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (14 : Int) ≤ v.norm := by omega
    have hnvq : (14 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 14 * baseR ≤ M_term * 14 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (10 : Int) ≤ v.norm := by omega
    have hnvq : (10 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 16 * baseR ≤ M_term * 10 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (13 : Int) ≤ v.norm := by omega
    have hnvq : (13 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 13 * baseR ≤ M_term * 13 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (21 : Int) ≤ v.norm := by omega
    have hnvq : (21 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 14 * baseR ≤ M_term * 21 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (31 : Int) ≤ v.norm := by omega
    have hnvq : (31 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 17 * baseR ≤ M_term * 31 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (43 : Int) ≤ v.norm := by omega
    have hnvq : (43 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 20 * baseR ≤ M_term * 43 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (57 : Int) ≤ v.norm := by omega
    have hnvq : (57 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 20 * baseR ≤ M_term * 57 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (73 : Int) ≤ v.norm := by omega
    have hnvq : (73 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 23 * baseR ≤ M_term * 73 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (91 : Int) ≤ v.norm := by omega
    have hnvq : (91 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 23 * baseR ≤ M_term * 91 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (111 : Int) ≤ v.norm := by omega
    have hnvq : (111 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 25 * baseR ≤ M_term * 111 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (133 : Int) ≤ v.norm := by omega
    have hnvq : (133 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 26 * baseR ≤ M_term * 133 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (157 : Int) ≤ v.norm := by omega
    have hnvq : (157 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 27 * baseR ≤ M_term * 157 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (183 : Int) ≤ v.norm := by omega
    have hnvq : (183 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 32 * baseR ≤ M_term * 183 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hnv : (197 : Int) ≤ v.norm := by omega
    have hnvq : (197 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hnv
    have hR : R ^ 29 * baseR ≤ M_term * 197 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith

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
    R ^ cnat * (M_term * (u.norm : ℚ)) ≤ phiB u v ∧ R ^ (cnat + 6) * baseR ≤ phiB u v := by
  set v' := v.subMul (sgn * q) u
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := by
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩ <;> omega
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
    have h1 := Vec2.norm_subMul u v (sgn * q)
    have h2 := d2_subMul u v (sgn * q)
    have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) = q * (sgn * (2 * u.dot v') + q * u.norm) := by
      dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
    dsimp only [v'] at h1 ⊢; rw [h1, h3, hd2'_sign]; ring
  have hd_old : |2 * u.dot v| = 2 * q * u.norm + ssame * |2 * u.dot v'| := by
    have h2 := d2_subMul u v (sgn * q)
    have h3 : sgn * (2 * u.dot v) = 2 * q * u.norm + ssame * |2 * u.dot v'| := by
      have h4 : sgn * (2 * u.dot v') = sgn * (2 * u.dot v) - 2 * q * u.norm := by
        dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
      linarith
    have h1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> decide
    have hpos : 0 ≤ 2 * q * u.norm + ssame * |2 * u.dot v'| := by rcases hsame_eq with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    rw [show |2 * u.dot v| = |sgn * (2 * u.dot v)| by rw [abs_mul sgn, h1, one_mul], h3, abs_of_nonneg hpos]
  have hNq : (2 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
  have hyq : (1 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast hv'_pos
  have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
  have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
  have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
  have htan1 : (1 / 2 : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) - (1 / 4 : ℚ) * (u.norm : ℚ) ≤ (v'.norm : ℚ) :=
    by simpa using amgm_tangent (by linarith) hcs (1 : ℚ)
  have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
  have hdq : ((|2 * u.dot v| : Int) : ℚ) = 2 * (q : ℚ) * (u.norm : ℚ) + (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hd_old
  rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩
  · have hb := hd2_bucket.1 rfl; have hd1 : (1 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hq2_dpos rfl
    unfold phiB; rw [if_pos hb]; unfold phi1
    have hR1 : R ^ 9 ≤ (9361 / 2500 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (9 + 6) * baseR ≤ (45144 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 9 * (M_term * (u.norm : ℚ)) ≤ (496133 / 125 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((2 : Int) : ℚ) ^ 2 = (4 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; unfold phiB; rw [if_neg (by omega), if_pos hb2]; unfold phi2
    have hR1 : R ^ 13 ≤ (67331 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (13 + 6) * baseR ≤ (81177 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 13 * (M_term * (u.norm : ℚ)) ≤ (3568543 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; unfold phiB; rw [if_neg (by omega), if_pos hb2]; unfold phi2
    have hR1 : R ^ 15 ≤ (5643 / 625 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (15 + 6) * baseR ≤ (217711 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 15 * (M_term * (u.norm : ℚ)) ≤ (1196316 / 125 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 17 ≤ (121073 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (17 + 6) * baseR ≤ (291943 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 17 * (M_term * (u.norm : ℚ)) ≤ (6416869 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 19 ≤ (81177 / 5000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (19 + 6) * baseR ≤ (195742 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 19 * (M_term * (u.norm : ℚ)) ≤ (4302381 / 250 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 19 ≤ (81177 / 5000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (19 + 6) * baseR ≤ (195742 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 19 * (M_term * (u.norm : ℚ)) ≤ (4302381 / 250 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 21 ≤ (217711 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (21 + 6) * baseR ≤ (262483 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 21 * (M_term * (u.norm : ℚ)) ≤ (11538683 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 23 ≤ (291943 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (23 + 6) * baseR ≤ (703961 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 23 * (M_term * (u.norm : ℚ)) ≤ (15472979 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 21 ≤ (217711 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (21 + 6) * baseR ≤ (262483 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 21 * (M_term * (u.norm : ℚ)) ≤ (11538683 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 26 ≤ (453339 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (26 + 6) * baseR ≤ (546568 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 26 * (M_term * (u.norm : ℚ)) ≤ (24026967 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((7 : Int) : ℚ) ^ 2 = (49 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 26 ≤ (453339 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (26 + 6) * baseR ≤ (546568 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 26 * (M_term * (u.norm : ℚ)) ≤ (24026967 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((7 : Int) : ℚ) ^ 2 = (49 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 23 ≤ (291943 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (23 + 6) * baseR ≤ (703961 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 23 * (M_term * (u.norm : ℚ)) ≤ (15472979 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((8 : Int) : ℚ) ^ 2 = (64 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 25 ≤ (97871 / 2500 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (25 + 6) * baseR ≤ (471993 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 25 * (M_term * (u.norm : ℚ)) ≤ (5187163 / 125 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((8 : Int) : ℚ) ^ 2 = (64 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (29 + 6) * baseR ≤ (1697461 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 29 * (M_term * (u.norm : ℚ)) ≤ (37309933 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((9 : Int) : ℚ) ^ 2 = (81 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (29 + 6) * baseR ≤ (1697461 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 29 * (M_term * (u.norm : ℚ)) ≤ (37309933 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((9 : Int) : ℚ) ^ 2 = (81 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 29 ≤ (703961 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (29 + 6) * baseR ≤ (1697461 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 29 * (M_term * (u.norm : ℚ)) ≤ (37309933 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((10 : Int) : ℚ) ^ 2 = (100 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 27 ≤ (262483 / 5000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (27 + 6) * baseR ≤ (1265851 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 27 * (M_term * (u.norm : ℚ)) ≤ (13911599 / 250 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((10 : Int) : ℚ) ^ 2 = (100 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 32 ≤ (68321 / 625 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (32 + 6) * baseR ≤ (1317939 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 32 * (M_term * (u.norm : ℚ)) ≤ (14484052 / 125 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((11 : Int) : ℚ) ^ 2 = (121 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 32 ≤ (68321 / 625 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (32 + 6) * baseR ≤ (1317939 / 5 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 32 * (M_term * (u.norm : ℚ)) ≤ (14484052 / 125 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((11 : Int) : ℚ) ^ 2 = (121 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 31 ≤ (471993 / 5000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (31 + 6) * baseR ≤ (2276233 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 31 * (M_term * (u.norm : ℚ)) ≤ (25015629 / 250 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((12 : Int) : ℚ) ^ 2 = (144 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (33 + 6) * baseR ≤ (3052347 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 33 * (M_term * (u.norm : ℚ)) ≤ (67090103 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((12 : Int) : ℚ) ^ 2 = (144 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (33 + 6) * baseR ≤ (3052347 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 33 * (M_term * (u.norm : ℚ)) ≤ (67090103 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((13 : Int) : ℚ) ^ 2 = (169 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 33 ≤ (1265851 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (33 + 6) * baseR ≤ (3052347 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 33 * (M_term * (u.norm : ℚ)) ≤ (67090103 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((13 : Int) : ℚ) ^ 2 = (169 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 31 ≤ (471993 / 5000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (31 + 6) * baseR ≤ (2276233 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 31 * (M_term * (u.norm : ℚ)) ≤ (25015629 / 250 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((14 : Int) : ℚ) ^ 2 = (196 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (35 + 6) * baseR ≤ (4093087 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 35 * (M_term * (u.norm : ℚ)) ≤ (89965433 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hsqq : ((14 : Int) : ℚ) ^ 2 = (196 : ℚ) := by norm_num
    rw [hnvq, hdq, hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (35 + 6) * baseR ≤ (4093087 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 35 * (M_term * (u.norm : ℚ)) ≤ (89965433 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hq15q : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq15
    have hmono : (977 * (225 * (u.norm : ℚ) + (v'.norm : ℚ) + 15 * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) - 11528 * (u.norm : ℚ) + 2020 * (30 * (u.norm : ℚ) + (-1) * ((|2 * u.dot v'| : Int) : ℚ))) ≤ 977 * (v.norm : ℚ) - 11528 * (u.norm : ℚ) + 2020 * ((|2 * u.dot v| : Int) : ℚ) := by
      rw [hnvq, hdq]
      have h1 : 0 ≤ ((q : ℚ) - 15) * (977 * ((q : ℚ) + 15) * (u.norm : ℚ) + 4040 * (u.norm : ℚ) + 977 * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
        apply mul_nonneg (by linarith); nlinarith
      simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 35 ≤ (1697461 / 10000 : ℚ) := by unfold R; norm_num
    have hR2 : R ^ (35 + 6) * baseR ≤ (4093087 / 10 : ℚ) := by unfold R baseR; norm_num
    have hM1 : R ^ 35 * (M_term * (u.norm : ℚ)) ≤ (89965433 / 500 : ℚ) * (u.norm : ℚ) := by
      have hMn : (0 : ℚ) ≤ M_term * (u.norm : ℚ) := by unfold M_term; linarith
      have := mul_le_mul_of_nonneg_right hR1 hMn; unfold M_term at this ⊢; linarith
    have hq15q : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq15
    have hmono : (977 * (225 * (u.norm : ℚ) + (v'.norm : ℚ) + 15 * (1) * ((|2 * u.dot v'| : Int) : ℚ)) - 11528 * (u.norm : ℚ) + 2020 * (30 * (u.norm : ℚ) + (1) * ((|2 * u.dot v'| : Int) : ℚ))) ≤ 977 * (v.norm : ℚ) - 11528 * (u.norm : ℚ) + 2020 * ((|2 * u.dot v| : Int) : ℚ) := by
      rw [hnvq, hdq]
      have h1 : 0 ≤ ((q : ℚ) - 15) * (977 * ((q : ℚ) + 15) * (u.norm : ℚ) + 4040 * (u.norm : ℚ) + 977 * (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
        apply mul_nonneg (by linarith); nlinarith
      simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
    exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩

theorem phi_step_budget {u v : Vec2} {sgn q : Int} {cnat crest : Nat}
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
    (hrest : LoopBudget crest (v.subMul (sgn * q) u) u) :
    LoopBudget (cnat + crest) u v := by
  set v' := v.subMul (sgn * q) u
  have hnu2 : 2 ≤ u.norm := by omega
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := by
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩ <;> omega
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
    have h1 := Vec2.norm_subMul u v (sgn * q)
    have h2 := d2_subMul u v (sgn * q)
    have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) = q * (sgn * (2 * u.dot v') + q * u.norm) := by
      dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
    dsimp only [v'] at h1 ⊢; rw [h1, h3, hd2'_sign]; ring
  have hd_old : |2 * u.dot v| = 2 * q * u.norm + ssame * |2 * u.dot v'| := by
    have h2 := d2_subMul u v (sgn * q)
    have h3 : sgn * (2 * u.dot v) = 2 * q * u.norm + ssame * |2 * u.dot v'| := by
      have h4 : sgn * (2 * u.dot v') = sgn * (2 * u.dot v) - 2 * q * u.norm := by
        dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
      linarith
    have h1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> decide
    have hpos : 0 ≤ 2 * q * u.norm + ssame * |2 * u.dot v'| := by rcases hsame_eq with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    rw [show |2 * u.dot v| = |sgn * (2 * u.dot v)| by rw [abs_mul sgn, h1, one_mul], h3, abs_of_nonneg hpos]
  have hnb_old : NontermBucket u v := by
    rcases hcond with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨hq15, _, _⟩ | ⟨hq15, _, _⟩
    · have h1 := hq2_dpos rfl; have h2 := hd2_bucket.1 rfl; exact Or.inl ⟨by linarith, h2, by linarith⟩
    · obtain ⟨h1, h2⟩ := hd2_bucket.2.1 rfl; exact Or.inr (Or.inl ⟨h1, h2, by linarith⟩)
    · obtain ⟨h1, h2⟩ := hd2_bucket.2.1 rfl; exact Or.inr (Or.inl ⟨h1, h2, by linarith⟩)
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨?_, hnb_old⟩))))))))))))))))
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hd2'_comm : |2 * v'.dot u| ≤ u.norm := by rw [hcomm]; exact hd2'_le
  have htb := phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket
  rcases hrest with ⟨rfl, _⟩ | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | ⟨hphi_r, hnb_r⟩
  · exact htb.2
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inl h1))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inl h2)))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inl h3))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10)))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12)))))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14)))))))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · have ht := term_le_M_term hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h15))))))))))))))))
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) htb.1
  · rw [pow_add, mul_assoc]
    have hstep : R ^ cnat * phiB v' u ≤ phiB u v := by
      have hNq : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
      have hyq : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
      have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
      have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
      have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
      have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
      have hdq : ((|2 * u.dot v| : Int) : ℚ) = 2 * (q : ℚ) * (u.norm : ℚ) + (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hd_old
      have hbk_next :
          (phiB v' u = 1509 * (u.norm : ℚ) - 500 * (v'.norm : ℚ) - 223 * ((|2 * u.dot v'| : Int) : ℚ) ∧
            4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) ∨
          (phiB v' u = 1415 * (u.norm : ℚ) + 74 * (v'.norm : ℚ) - 206 * ((|2 * u.dot v'| : Int) : ℚ) ∧
            5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) ∨
          (phiB v' u = 977 * (u.norm : ℚ) - 11528 * (v'.norm : ℚ) + 2020 * ((|2 * u.dot v'| : Int) : ℚ) ∧
            7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ)) := by
        rcases hnb_r with ⟨a, b, d⟩ | ⟨a, b, d⟩ | a
        · unfold phiB; rw [if_pos b]; unfold phi1; rw [hcomm] at a b d ⊢
          exact Or.inl ⟨rfl, by exact_mod_cast le_of_lt a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩
        · unfold phiB; rw [if_neg (by omega), if_pos b]; unfold phi2; rw [hcomm] at a b d ⊢
          exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩)
        · unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3; rw [hcomm] at a ⊢
          exact Or.inr (Or.inr ⟨rfl, by exact_mod_cast a⟩)
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩
      · have hb := hd2_bucket.1 rfl; rw [show phiB u v = phi1 u v by unfold phiB; exact if_pos hb]; unfold phi1; rw [hnvq, hdq]
        have hm := main_step_2_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((2 : Int) : ℚ) ^ 2 = (4 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; rw [show phiB u v = phi2 u v by unfold phiB; rw [if_neg (by omega), if_pos hb2]]; unfold phi2; rw [hnvq, hdq]
        have hm := main_step_3_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; rw [show phiB u v = phi2 u v by unfold phiB; rw [if_neg (by omega), if_pos hb2]]; unfold phi2; rw [hnvq, hdq]
        have hm := main_step_3_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_4_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_4_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_5_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_5_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_6_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_6_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_7_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((7 : Int) : ℚ) ^ 2 = (49 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_7_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((7 : Int) : ℚ) ^ 2 = (49 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_8_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((8 : Int) : ℚ) ^ 2 = (64 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_8_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((8 : Int) : ℚ) ^ 2 = (64 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_9_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((9 : Int) : ℚ) ^ 2 = (81 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_9_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((9 : Int) : ℚ) ^ 2 = (81 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_10_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((10 : Int) : ℚ) ^ 2 = (100 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_10_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((10 : Int) : ℚ) ^ 2 = (100 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_11_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((11 : Int) : ℚ) ^ 2 = (121 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_11_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((11 : Int) : ℚ) ^ 2 = (121 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_12_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((12 : Int) : ℚ) ^ 2 = (144 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_12_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((12 : Int) : ℚ) ^ 2 = (144 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_13_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((13 : Int) : ℚ) ^ 2 = (169 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_13_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((13 : Int) : ℚ) ^ 2 = (169 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_14_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((14 : Int) : ℚ) ^ 2 = (196 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_14_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((14 : Int) : ℚ) ^ 2 = (196 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_15_m hNq hyq hDq hDNq hcs hbk_next
        have hq15q : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq15
        have h1 : 0 ≤ ((q : ℚ) - 15) * (977 * ((q : ℚ) + 15) * (u.norm : ℚ) + 4040 * (u.norm : ℚ) + 977 * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_15_p hNq hyq hDq hDNq hcs hbk_next
        have hq15q : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq15
        have h1 : 0 ≤ ((q : ℚ) - 15) * (977 * ((q : ℚ) + 15) * (u.norm : ℚ) + 4040 * (u.norm : ℚ) + 977 * (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hphi_r (pow_nonneg (le_of_lt R_pos) cnat)) hstep

theorem r0_bound_cycles {u v : Vec2} {sgn q : Int} {c0 crest : Nat}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hnu : 1 ≤ u.norm) (huv : u.norm ≤ v.norm) (hnv_max : v.norm ≤ 2 * 131071^2)
    (hv'_pos : 1 ≤ (v.subMul (sgn * q) u).norm)
    (hv'_lt : (v.subMul (sgn * q) u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul (sgn * q) u)| ≤ u.norm)
    (ssame : Int) (hsame_eq : ssame = 1 ∨ ssame = -1)
    (hd2'_sign : sgn * (2 * u.dot (v.subMul (sgn * q) u)) = ssame * |2 * u.dot (v.subMul (sgn * q) u)|)
    (hcond : R0Cond q ssame c0)
    (hrest : LoopBudget crest (v.subMul (sgn * q) u) u) :
    c0 + crest ≤ 173 := by
  set v' := v.subMul (sgn * q) u
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hc0_le39 : c0 ≤ 39 := by
    rcases hcond with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  rcases hrest with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
    ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
    ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨hphi_r, hnb_r⟩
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
  · omega
  · omega
  · omega
  · omega
  · have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
      have h1 := Vec2.norm_subMul u v (sgn * q)
      have h2 := d2_subMul u v (sgn * q)
      have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) = q * (sgn * (2 * u.dot v') + q * u.norm) := by
        dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
      dsimp only [v'] at h1 ⊢; rw [h1, h3, hd2'_sign]; ring
    have hNq : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
    have hyq : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
    have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
    have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
    have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
    have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
    have hbk_next :
        (phiB v' u = 1509 * (u.norm : ℚ) - 500 * (v'.norm : ℚ) - 223 * ((|2 * u.dot v'| : Int) : ℚ) ∧
          4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) ∨
        (phiB v' u = 1415 * (u.norm : ℚ) + 74 * (v'.norm : ℚ) - 206 * ((|2 * u.dot v'| : Int) : ℚ) ∧
          5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) ∨
        (phiB v' u = 977 * (u.norm : ℚ) - 11528 * (v'.norm : ℚ) + 2020 * ((|2 * u.dot v'| : Int) : ℚ) ∧
          7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ)) := by
      rcases hnb_r with ⟨a, b, d⟩ | ⟨a, b, d⟩ | a
      · unfold phiB; rw [if_pos b]; unfold phi1; rw [hcomm] at a b d ⊢
        exact Or.inl ⟨rfl, by exact_mod_cast le_of_lt a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩
      · unfold phiB; rw [if_neg (by omega), if_pos b]; unfold phi2; rw [hcomm] at a b d ⊢
        exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩)
      · unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3; rw [hcomm] at a ⊢
        exact Or.inr (Or.inr ⟨rfl, by exact_mod_cast a⟩)
    have hr0 : R ^ c0 * phiB v' u ≤ M_init * R ^ 8 * (v.norm : ℚ) := by
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩ | ⟨hq15, rfl, rfl⟩
      · rw [hnvq]; have hm := r0_step_1_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((1 : Int) : ℚ) ^ 2 = (1 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_2_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((2 : Int) : ℚ) ^ 2 = (4 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_2_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((2 : Int) : ℚ) ^ 2 = (4 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_3_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_3_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_4_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_4_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_5_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_5_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_6_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_6_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_7_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((7 : Int) : ℚ) ^ 2 = (49 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_7_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((7 : Int) : ℚ) ^ 2 = (49 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_8_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((8 : Int) : ℚ) ^ 2 = (64 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_8_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((8 : Int) : ℚ) ^ 2 = (64 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_9_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((9 : Int) : ℚ) ^ 2 = (81 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_9_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((9 : Int) : ℚ) ^ 2 = (81 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_10_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((10 : Int) : ℚ) ^ 2 = (100 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_10_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((10 : Int) : ℚ) ^ 2 = (100 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_11_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((11 : Int) : ℚ) ^ 2 = (121 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_11_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((11 : Int) : ℚ) ^ 2 = (121 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_12_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((12 : Int) : ℚ) ^ 2 = (144 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_12_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((12 : Int) : ℚ) ^ 2 = (144 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_13_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((13 : Int) : ℚ) ^ 2 = (169 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_13_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((13 : Int) : ℚ) ^ 2 = (169 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_14_m hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((14 : Int) : ℚ) ^ 2 = (196 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_14_p hNq hyq hDq hDNq hcs hbk_next
        have hsqq : ((14 : Int) : ℚ) ^ 2 = (196 : ℚ) := by norm_num
        rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_15_m hNq hyq hDq hDNq hcs hbk_next
        have hq15q : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq15
        have h1 : 0 ≤ ((q : ℚ) - 15) * (((q : ℚ) + 15) * (u.norm : ℚ) + (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; positivity
        have hmono : M_init * R ^ 8 * (225 * (u.norm : ℚ) + (v'.norm : ℚ) + (15 * -1) * ((|2 * u.dot v'| : Int) : ℚ)) ≤ M_init * R ^ 8 * ((q : ℚ) ^ 2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hMR_nn; linarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_15_p hNq hyq hDq hDNq hcs hbk_next
        have hq15q : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq15
        have h1 : 0 ≤ ((q : ℚ) - 15) * (((q : ℚ) + 15) * (u.norm : ℚ) + (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; positivity
        have hmono : M_init * R ^ 8 * (225 * (u.norm : ℚ) + (v'.norm : ℚ) + (15 * 1) * ((|2 * u.dot v'| : Int) : ℚ)) ≤ M_init * R ^ 8 * ((q : ℚ) ^ 2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hMR_nn; linarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
    have htot : R ^ (c0 + crest) * baseR ≤ M_init * R ^ 8 * (2 * 131071^2 : ℚ) := by
      have h1 : R ^ (c0 + crest) * baseR ≤ R ^ c0 * phiB v' u := by
        rw [pow_add, mul_assoc]; exact mul_le_mul_of_nonneg_left hphi_r (pow_nonneg (le_of_lt R_pos) c0)
      have h2 : (v.norm : ℚ) ≤ (2 * 131071^2 : ℚ) := by exact_mod_cast hnv_max
      have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; positivity
      exact le_trans (le_trans h1 hr0) (mul_le_mul_of_nonneg_left h2 hMR_nn)
    have hstrict : M_init * R ^ 8 * (2 * 131071^2 : ℚ) < R ^ 174 * baseR := by
      have h1 : M_init * (2 * 131071^2 : ℚ) < R ^ 166 * baseR := by unfold M_init R baseR; norm_num
      have hR8 : (0 : ℚ) < R ^ 8 := pow_pos R_pos 8
      have hmul := mul_lt_mul_of_pos_right h1 hR8
      have hpow : R ^ 166 * baseR * R ^ 8 = R ^ 174 * baseR := by rw [show (174 : Nat) = 166 + 8 by decide, pow_add]; ring
      linarith
    by_contra hgt
    have h174 : 174 ≤ c0 + crest := by omega
    have hpow_le : R ^ 174 * baseR ≤ R ^ (c0 + crest) * baseR :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ R_ge_one h174) (le_of_lt baseR_pos)
    linarith

end HermiteSVP.Fast209
