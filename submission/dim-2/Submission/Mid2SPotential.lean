import Submission.Gauss

namespace HermiteSVP.Mid2S

open HermiteSVP.Gauss35

def R : ℚ := 2277 / 2000
def baseR : ℚ := 1000
def M_init : ℚ := 865
def M_term : ℚ := 865

lemma R_pos : (0 : ℚ) < R := by unfold R; norm_num
lemma R_ge_one : (1 : ℚ) ≤ R := by unfold R; norm_num
lemma baseR_pos : (0 : ℚ) < baseR := by unfold baseR; norm_num

def phi1 (u v : Vec2) : ℚ := 900 * (v.norm : ℚ) - 500 * (u.norm : ℚ) + 0 * ((|2 * u.dot v| : Int) : ℚ)
def phi2 (u v : Vec2) : ℚ := 907 * (v.norm : ℚ) + 0 * (u.norm : ℚ) + 0 * ((|2 * u.dot v| : Int) : ℚ)
def phi3 (u v : Vec2) : ℚ := 617 * (v.norm : ℚ) - 15000 * (u.norm : ℚ) + 2812 * ((|2 * u.dot v| : Int) : ℚ)

def phiB (u v : Vec2) : ℚ :=
  if |2 * u.dot v| < 5 * u.norm then phi1 u v
  else if |2 * u.dot v| < 7 * u.norm then phi2 u v
  else phi3 u v

def NontermBucket (u v : Vec2) : Prop :=
  (4 * u.norm < |2 * u.dot v| ∧ |2 * u.dot v| < 5 * u.norm ∧ v.norm < 2 * |2 * u.dot v| - 3 * u.norm) ∨
  (5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm ∧ v.norm < 3 * |2 * u.dot v| - 8 * u.norm) ∨
  (7 * u.norm ≤ |2 * u.dot v|)

def LoopBudget (c : Nat) (u v : Vec2) : Prop :=
  (c = 6 ∧ |2 * u.dot v| < 5 * u.norm) ∨
  (c = 10 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
  (c = 14 ∧ 2 ≤ u.norm ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 16 ∧ 6 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 13 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
  (c = 16 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
  (c = 17 ∧ 11 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 6 * (|2 * u.dot v| - 6 * u.norm)) ∨
  (c = 22 ∧ 37 * u.norm ≤ v.norm) ∨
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

theorem roundPos_div6_case {d2 nu : Int} (hd2 : 12 * nu ≤ d2) (heven : 2 ∣ d2) (hnu : 0 < nu) :
    (roundPos d2 nu = 6 ∧ 0 ≤ d2 - 2 * 6 * nu) ∨ 7 ≤ roundPos d2 nu := by
  have h6 : 6 ≤ roundPos d2 nu := roundPos_ge (by omega) heven hnu
  by_cases h7 : 7 ≤ roundPos d2 nu
  · exact Or.inr h7
  · exact Or.inl ⟨by omega, by omega⟩

theorem norm_subMul_d2 (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - q * (2 * u.dot v - q * u.norm) :=
  Vec2.norm_subMul u v q

theorem d2_subMul (u v : Vec2) (q : Int) :
    2 * u.dot (v.subMul q u) = 2 * u.dot v - 2 * q * u.norm := by
  rw [Vec2.dot_subMul]; ring

def vecNeg (v : Vec2) : Vec2 := ⟨-v.x, -v.y⟩
theorem vecNeg_norm (v : Vec2) : (vecNeg v).norm = v.norm := by unfold vecNeg Vec2.norm; ring
theorem vecNeg_dot_right (u v : Vec2) : u.dot (vecNeg v) = -(u.dot v) := by unfold vecNeg Vec2.dot; ring
theorem vecNeg_dot_left (u v : Vec2) : (vecNeg u).dot v = -(u.dot v) := by unfold vecNeg Vec2.dot; ring
theorem vecNeg_det_right (u v : Vec2) : u.det (vecNeg v) = -(u.det v) := by unfold vecNeg Vec2.det; ring
theorem vecNeg_det_left (u v : Vec2) : (vecNeg u).det v = -(u.det v) := by unfold vecNeg Vec2.det; ring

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

theorem q2_exitU_reduced (u v : Vec2)
    (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hd2_pos : 0 ≤ 2 * u.dot v)
    (hd2_lt5 : 2 * u.dot v < 5 * u.norm)
    (hge : u.norm ≤ (v.subMul 2 u).norm) :
    ∃ v', u.det v' = u.det v ∧ u.norm ≤ v'.norm ∧ |2 * u.dot v'| ≤ u.norm := by
  have habs : |2 * u.dot v| = 2 * u.dot v := abs_of_nonneg hd2_pos
  by_cases h3 : |2 * u.dot v| ≤ 3 * u.norm
  · exact early_exit_reduced u v hnu hlt hd2_nv h3
  · refine ⟨v.subMul 2 u, Vec2.det_subMul u v 2, hge, ?_⟩
    rw [d2_subMul, abs_le]; constructor <;> linarith

theorem q2_sign_exit (u v : Vec2)
    (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hd2_pos : 0 ≤ 2 * u.dot v)
    (hv'_pos : 1 ≤ (v.subMul 2 u).norm)
    (hdone : (v.subMul 2 u).norm < u.norm)
    (hd2'_le0 : 2 * u.dot (v.subMul 2 u) ≤ 0) :
    3 * u.norm < 2 * u.dot v ∧ 2 ≤ u.norm ∧ |2 * u.dot (v.subMul 2 u)| ≤ (v.subMul 2 u).norm := by
  have habs : |2 * u.dot v| = 2 * u.dot v := abs_of_nonneg hd2_pos
  have hnv' := Vec2.norm_subMul u v 2
  have hd2' := d2_subMul u v 2
  have h3 : 3 * u.norm < 2 * u.dot v := by nlinarith
  have hnu2 : 2 ≤ u.norm := by omega
  refine ⟨h3, hnu2, ?_⟩
  rw [abs_of_nonpos hd2'_le0]; linarith

theorem r0_q1_sign_exit (u v : Vec2)
    (hle : u.norm ≤ v.norm) (hgt : u.norm < 2 * u.dot v)
    (hd2'_le0 : 2 * u.dot (v.subMul 1 u) ≤ 0) :
    |2 * u.dot (v.subMul 1 u)| ≤ (v.subMul 1 u).norm := by
  have hnv' := Vec2.norm_subMul u v 1
  have hd2' := d2_subMul u v 1
  rw [abs_of_nonpos hd2'_le0]; linarith

theorem vec_cauchy_schwarz (u v : Vec2) : (u.dot v)^2 ≤ u.norm * v.norm := by
  have h : 0 ≤ (u.x * v.y - u.y * v.x)^2 := sq_nonneg _
  unfold Vec2.dot Vec2.norm; nlinarith

theorem cs_q (u v : Vec2) : (((|2 * u.dot v| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v.norm : ℚ) := by
  have hcs := vec_cauchy_schwarz u v
  have h1 : (|2 * u.dot v|)^2 = 4 * (u.dot v)^2 := by rw [sq_abs]; ring
  have h2 : (|2 * u.dot v|)^2 ≤ 4 * u.norm * v.norm := by linarith
  exact_mod_cast h2

lemma cs_bound_5 {N y D : ℚ} (hN : 0 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hcs : D^2 ≤ 4 * N * y) (h5 : 5 * y ≤ D) :
    5 * D ≤ 4 * N := by
  by_cases hD0 : D = 0
  · rw [hD0]; linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    nlinarith

lemma cs_bound_7 {N y D : ℚ} (hN : 0 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hcs : D^2 ≤ 4 * N * y) (h7 : 7 * y ≤ D) :
    7 * D ≤ 4 * N := by
  by_cases hD0 : D = 0
  · rw [hD0]; linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
    nlinarith

lemma amgm_tangent {N y D : ℚ} (t0 : ℚ) (hN : 0 < N) (hcs : D^2 ≤ 4 * N * y) :
    (t0 / 2) * D - (t0^2 / 4) * N ≤ y := by
  have hsq : 0 ≤ (t0 * N - D)^2 := sq_nonneg _
  have hmul : 0 ≤ 4 * N * (y - ((t0 / 2) * D - (t0^2 / 4) * N)) := by nlinarith
  nlinarith

lemma phi1_nonneg (N y D : ℚ) (hN : 0 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (h4y : 4 * y ≤ D) :
    0 ≤ 900 * N - 500 * y + 0 * D := by linarith

lemma phi2_nonneg (N y D : ℚ) (hN : 0 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) :
    0 ≤ 907 * N + 0 * y + 0 * D := by linarith

lemma phi3_nonneg (N y D : ℚ) (hN : 0 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (h7y : 7 * y ≤ D) :
    0 ≤ 617 * N - 15000 * y + 2812 * D := by linarith

theorem term_ge3_le_M_term {c : Nat} {u v : Vec2} (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hd2_nv : |2 * u.dot v| ≤ v.norm) (hv3 : 3 ≤ v.norm)
    (hterm : (c = 6 ∧ |2 * u.dot v| < 5 * u.norm) ∨
             (c = 10 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
             (c = 14 ∧ 2 ≤ u.norm ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
             (c = 16 ∧ 6 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
             (c = 13 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
             (c = 16 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
             (c = 17 ∧ 11 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 6 * (|2 * u.dot v| - 6 * u.norm)) ∨
             (c = 22 ∧ 37 * u.norm ≤ v.norm)) :
    R ^ c * baseR ≤ M_term * (v.norm : ℚ) := by
  rcases hterm with ⟨rfl, _⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h5, hn⟩ | ⟨rfl, h6, hn⟩ | ⟨rfl, h7, hn⟩ | ⟨rfl, h9, hn⟩ | ⟨rfl, h11, hn⟩ | ⟨rfl, h37⟩
  · have hv : (3 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hv3
    have hc : R ^ 6 * baseR ≤ M_term * 3 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (7 : Int) ≤ v.norm := by omega
    have hv : (7 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 10 * baseR ≤ M_term * 7 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (14 : Int) ≤ v.norm := by omega
    have hv : (14 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 14 * baseR ≤ M_term * 14 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (10 : Int) ≤ v.norm := by omega
    have hv : (10 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 16 * baseR ≤ M_term * 10 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (13 : Int) ≤ v.norm := by omega
    have hv : (13 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 13 * baseR ≤ M_term * 13 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (21 : Int) ≤ v.norm := by omega
    have hv : (21 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 16 * baseR ≤ M_term * 21 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (31 : Int) ≤ v.norm := by omega
    have hv : (31 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 17 * baseR ≤ M_term * 31 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith
  · have hvi : (37 : Int) ≤ v.norm := by omega
    have hv : (37 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast hvi
    have hc : R ^ 22 * baseR ≤ M_term * 37 := by unfold R baseR M_term; norm_num
    have hM : (0 : ℚ) ≤ M_term := by unfold M_term; norm_num
    nlinarith

lemma main_step_2_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 9 * phi_next ≤ (900) * (4 * N + y + (2) * D) + (-500) * N + (0) * (4 * N + (1) * D) := by
  have hRc : R ^ 9 ≤ (32137 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (289 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_3_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 13 * phi_next ≤ (907) * (9 * N + y + (-3) * D) + (0) * N + (0) * (6 * N + (-1) * D) := by
  have hRc : R ^ 13 ≤ (53993 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (321 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_3_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 15 * phi_next ≤ (907) * (9 * N + y + (3) * D) + (0) * N + (0) * (6 * N + (1) * D) := by
  have hRc : R ^ 15 ≤ (4374 / 625 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (247 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_4_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 18 * phi_next ≤ (617) * (16 * N + y + (-4) * D) + (-15000) * N + (2812) * (8 * N + (-1) * D) := by
  have hRc : R ^ 18 ≤ (4131 / 400 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (249 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_4_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 18 * phi_next ≤ (617) * (16 * N + y + (4) * D) + (-15000) * N + (2812) * (8 * N + (1) * D) := by
  have hRc : R ^ 18 ≤ (4131 / 400 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (63 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_5_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * phi_next ≤ (617) * (25 * N + y + (-5) * D) + (-15000) * N + (2812) * (10 * N + (-1) * D) := by
  have hRc : R ^ 22 ≤ (173511 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (9 / 40 : ℚ) (by linarith) hcs
    linarith

lemma main_step_5_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * phi_next ≤ (617) * (25 * N + y + (5) * D) + (-15000) * N + (2812) * (10 * N + (1) * D) := by
  have hRc : R ^ 22 ≤ (173511 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (99 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_6_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 23 * phi_next ≤ (617) * (36 * N + y + (-6) * D) + (-15000) * N + (2812) * (12 * N + (-1) * D) := by
  have hRc : R ^ 23 ≤ (197543 / 10000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (87 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_6_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 28 * phi_next ≤ (617) * (36 * N + y + (6) * D) + (-15000) * N + (2812) * (12 * N + (1) * D) := by
  have hRc : R ^ 28 ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (351 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_7_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 28 * phi_next ≤ (617) * (49 * N + y + (-7) * D) + (-15000) * N + (2812) * (14 * N + (-1) * D) := by
  have hRc : R ^ 28 ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (271 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma main_step_7_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 28 * phi_next ≤ (617) * (49 * N + y + (7) * D) + (-15000) * N + (2812) * (14 * N + (1) * D) := by
  have hRc : R ^ 28 ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (187 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma MR8_lb : (244163 / 100 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; norm_num

lemma r0_step_1_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 8 * phi_next ≤ M_init * R ^ 8 * (1 * N + y + (1) * D) := by
  have hRc : R ^ 8 ≤ (28227 / 10000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 1 * N + y + (1) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (243 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma r0_step_2_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 12 * phi_next ≤ M_init * R ^ 8 * (4 * N + y + (-2) * D) := by
  have hRc : R ^ 12 ≤ (2964 / 625 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 4 * N + y + (-2) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (209 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma r0_step_2_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 12 * phi_next ≤ M_init * R ^ 8 * (4 * N + y + (2) * D) := by
  have hRc : R ^ 12 ≤ (2964 / 625 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 4 * N + y + (2) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith

lemma r0_step_3_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 16 * phi_next ≤ M_init * R ^ 8 * (9 * N + y + (-3) * D) := by
  have hRc : R ^ 16 ≤ (79677 / 10000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 9 * N + y + (-3) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith

lemma r0_step_3_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 19 * phi_next ≤ M_init * R ^ 8 * (9 * N + y + (3) * D) := by
  have hRc : R ^ 19 ≤ (117579 / 10000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 9 * N + y + (3) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith

lemma r0_step_4_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * phi_next ≤ M_init * R ^ 8 * (16 * N + y + (-4) * D) := by
  have hRc : R ^ 22 ≤ (173511 / 10000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 16 * N + y + (-4) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (73 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma r0_step_4_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 22 * phi_next ≤ M_init * R ^ 8 * (16 * N + y + (4) * D) := by
  have hRc : R ^ 22 ≤ (173511 / 10000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 16 * N + y + (4) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith

lemma r0_step_5_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 26 * phi_next ≤ M_init * R ^ 8 * (25 * N + y + (-5) * D) := by
  have hRc : R ^ 26 ≤ (145757 / 5000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 25 * N + y + (-5) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (19 / 200 : ℚ) (by linarith) hcs
    linarith

lemma r0_step_5_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 26 * phi_next ≤ M_init * R ^ 8 * (25 * N + y + (5) * D) := by
  have hRc : R ^ 26 ≤ (145757 / 5000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 25 * N + y + (5) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith

lemma r0_step_6_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 27 * phi_next ≤ M_init * R ^ 8 * (36 * N + y + (-6) * D) := by
  have hRc : R ^ 27 ≤ (331889 / 10000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 36 * N + y + (-6) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith

lemma r0_step_6_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 32 * phi_next ≤ M_init * R ^ 8 * (36 * N + y + (6) * D) := by
  have hRc : R ^ 32 ≤ (63483 / 1000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 36 * N + y + (6) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (201 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma r0_step_7_m {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 32 * phi_next ≤ M_init * R ^ 8 * (49 * N + y + (-7) * D) := by
  have hRc : R ^ 32 ≤ (63483 / 1000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 49 * N + y + (-7) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (131 / 1000 : ℚ) (by linarith) hcs
    linarith

lemma r0_step_7_p {N y D phi_next : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N)
    (hcs : D^2 ≤ 4 * N * y)
    (hbk : (phi_next = 900 * N - 500 * y + 0 * D ∧ 4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨
           (phi_next = 907 * N + 0 * y + 0 * D ∧ 5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨
           (phi_next = 617 * N - 15000 * y + 2812 * D ∧ 7 * y ≤ D)) :
    R ^ 32 * phi_next ≤ M_init * R ^ 8 * (49 * N + y + (7) * D) := by
  have hRc : R ^ 32 ≤ (63483 / 1000 : ℚ) := by unfold R; norm_num
  have hMR := MR8_lb
  have hnv_nn : (0 : ℚ) ≤ 49 * N + y + (7) * D := by nlinarith
  have hMRmul := mul_le_mul_of_nonneg_right hMR hnv_nn
  rcases hbk with ⟨rfl, h4y, h5y, hnt⟩ | ⟨rfl, h5y, h7y, hnt⟩ | ⟨rfl, h7y⟩
  · have hnn := phi1_nonneg N y D (by linarith) hy hD hDN h4y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs5 := cs_bound_5 (by linarith) hy hD hcs h5y
    have hnn := phi2_nonneg N y D (by linarith) hy hD
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    linarith
  · have hcs7 := cs_bound_7 (by linarith) hy hD hcs h7y
    have hnn := phi3_nonneg N y D (by linarith) hy hD h7y
    have hle := mul_le_mul_of_nonneg_right hRc hnn
    have htg := amgm_tangent (9 / 200 : ℚ) (by linarith) hcs
    linarith

def MainCond (q ssame : Int) (c : Nat) : Prop :=
  (q = 2 ∧ ssame = 1 ∧ c = 9) ∨
  (q = 3 ∧ ssame = -1 ∧ c = 13) ∨
  (q = 3 ∧ ssame = 1 ∧ c = 15) ∨
  (q = 4 ∧ ssame = -1 ∧ c = 18) ∨
  (q = 4 ∧ ssame = 1 ∧ c = 18) ∨
  (q = 5 ∧ ssame = -1 ∧ c = 22) ∨
  (q = 5 ∧ ssame = 1 ∧ c = 22) ∨
  (q = 6 ∧ ssame = -1 ∧ c = 23) ∨
  (q = 6 ∧ ssame = 1 ∧ c = 28) ∨
  (7 ≤ q ∧ ssame = -1 ∧ c = 28) ∨
  (7 ≤ q ∧ ssame = 1 ∧ c = 28)

def R0Cond (q ssame : Int) (c0 : Nat) : Prop :=
  (q = 1 ∧ ssame = 1 ∧ c0 = 8) ∨
  (q = 2 ∧ ssame = -1 ∧ c0 = 12) ∨
  (q = 2 ∧ ssame = 1 ∧ c0 = 12) ∨
  (q = 3 ∧ ssame = -1 ∧ c0 = 16) ∨
  (q = 3 ∧ ssame = 1 ∧ c0 = 19) ∨
  (q = 4 ∧ ssame = -1 ∧ c0 = 22) ∨
  (q = 4 ∧ ssame = 1 ∧ c0 = 22) ∨
  (q = 5 ∧ ssame = -1 ∧ c0 = 26) ∨
  (q = 5 ∧ ssame = 1 ∧ c0 = 26) ∨
  (q = 6 ∧ ssame = -1 ∧ c0 = 27) ∨
  (q = 6 ∧ ssame = 1 ∧ c0 = 32) ∨
  (7 ≤ q ∧ ssame = -1 ∧ c0 = 32) ∨
  (7 ≤ q ∧ ssame = 1 ∧ c0 = 32)

theorem phi_step_term_bounds {u v : Vec2} {q ssame : Int} {cnat : Nat}
    (hnu : 2 ≤ u.norm) (hv'_pos : 1 ≤ (v.subMul q u).norm)
    (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
    (hd2'_sign : 2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)|)
    (hq2_dpos : q = 2 → 1 ≤ |2 * u.dot (v.subMul q u)|)
    (hd2_bucket : (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
                  (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
                  (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|))
    (hcond : MainCond q ssame cnat) :
    R ^ cnat * (M_term * (u.norm : ℚ)) ≤ phiB u v ∧ R ^ (cnat + 6) * baseR ≤ phiB u v := by
  set v' := v.subMul q u
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
    have h1 := Vec2.norm_subMul u v q
    have h2 := d2_subMul u v q
    have h3 : 2 * u.dot v - q * u.norm = ssame * |2 * u.dot v'| + q * u.norm := by dsimp only [v'] at h2 ⊢; linarith
    dsimp only [v'] at h1 ⊢; rw [h1, h3]; ring
  have hd2_eq : |2 * u.dot v| = 2 * q * u.norm + ssame * |2 * u.dot v'| := by
    have h2 := d2_subMul u v q
    have hq2 : 2 ≤ q := by
      rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq7, _, _⟩ | ⟨hq7, _, _⟩ <;> omega
    have hpos : 0 ≤ 2 * u.dot v := by
      have : |2 * u.dot v'| ≤ u.norm := hd2'_le
      have hss : ssame = 1 ∨ ssame = -1 := by
        rcases hcond with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
      rcases hss with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    rw [abs_of_nonneg hpos]; dsimp only [v'] at h2 ⊢; linarith
  have hNq : (2 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
  have hyq : (1 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast hv'_pos
  have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
  have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
  have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
  have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
  have hdq : ((|2 * u.dot v| : Int) : ℚ) = 2 * (q : ℚ) * (u.norm : ℚ) + (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hd2_eq
  rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩
  · have hb := hd2_bucket.1 rfl; rw [show phiB u v = phi1 u v by unfold phiB; exact if_pos hb]; unfold phi1; rw [hnvq, hdq]
    have hd1 : (1 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hq2_dpos rfl
    have hRc : R ^ 9 ≤ (32137 / 10000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (9 + 6) ≤ (4374 / 625 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 9 * (M_term * (u.norm : ℚ)) ≤ (32137 / 10000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (9 + 6) * baseR ≤ (4374 / 625 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have hsqq : ((2 : Int) : ℚ) ^ 2 = (4 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; rw [show phiB u v = phi2 u v by unfold phiB; rw [if_neg (by omega), if_pos hb2]]; unfold phi2; rw [hnvq, hdq]
    have hRc : R ^ 13 ≤ (53993 / 10000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (13 + 6) ≤ (117579 / 10000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 13 * (M_term * (u.norm : ℚ)) ≤ (53993 / 10000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (13 + 6) * baseR ≤ (117579 / 10000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have htg := amgm_tangent (1 : ℚ) (by linarith) hcs
    have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; rw [show phiB u v = phi2 u v by unfold phiB; rw [if_neg (by omega), if_pos hb2]]; unfold phi2; rw [hnvq, hdq]
    have hRc : R ^ 15 ≤ (4374 / 625 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (15 + 6) ≤ (38101 / 2500 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 15 * (M_term * (u.norm : ℚ)) ≤ (4374 / 625 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (15 + 6) * baseR ≤ (38101 / 2500 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have hsqq : ((3 : Int) : ℚ) ^ 2 = (9 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 18 ≤ (4131 / 400 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (18 + 6) ≤ (112451 / 5000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 18 * (M_term * (u.norm : ℚ)) ≤ (4131 / 400 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (18 + 6) * baseR ≤ (112451 / 5000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have htg := amgm_tangent (1 : ℚ) (by linarith) hcs
    have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 18 ≤ (4131 / 400 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (18 + 6) ≤ (112451 / 5000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 18 * (M_term * (u.norm : ℚ)) ≤ (4131 / 400 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (18 + 6) * baseR ≤ (112451 / 5000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have hsqq : ((4 : Int) : ℚ) ^ 2 = (16 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 22 ≤ (173511 / 10000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (22 + 6) ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 22 * (M_term * (u.norm : ℚ)) ≤ (173511 / 10000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (22 + 6) * baseR ≤ (75571 / 2000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have htg := amgm_tangent (1 : ℚ) (by linarith) hcs
    have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 22 ≤ (173511 / 10000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (22 + 6) ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 22 * (M_term * (u.norm : ℚ)) ≤ (173511 / 10000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (22 + 6) * baseR ≤ (75571 / 2000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have hsqq : ((5 : Int) : ℚ) ^ 2 = (25 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 23 ≤ (197543 / 10000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (23 + 6) ≤ (107547 / 2500 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 23 * (M_term * (u.norm : ℚ)) ≤ (197543 / 10000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (23 + 6) * baseR ≤ (107547 / 2500 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have htg := amgm_tangent (1 : ℚ) (by linarith) hcs
    have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 28 ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (28 + 6) ≤ (164571 / 2000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 28 * (M_term * (u.norm : ℚ)) ≤ (75571 / 2000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (28 + 6) * baseR ≤ (164571 / 2000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have hsqq : ((6 : Int) : ℚ) ^ 2 = (36 : ℚ) := by norm_num
    rw [hsqq]; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 28 ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (28 + 6) ≤ (164571 / 2000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 28 * (M_term * (u.norm : ℚ)) ≤ (75571 / 2000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (28 + 6) * baseR ≤ (164571 / 2000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have htg := amgm_tangent (1 : ℚ) (by linarith) hcs
    have hq7q : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
    have h1 : 0 ≤ ((q : ℚ) - 7) * (617 * ((q : ℚ) + 7) * (u.norm : ℚ) + 5624 * (u.norm : ℚ) + 617 * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
      apply mul_nonneg (by linarith); nlinarith
    simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩
  · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
    have hRc : R ^ 28 ≤ (75571 / 2000 : ℚ) := by unfold R; norm_num
    have hRc6 : R ^ (28 + 6) ≤ (164571 / 2000 : ℚ) := by unfold R; norm_num
    have hM1 : R ^ 28 * (M_term * (u.norm : ℚ)) ≤ (75571 / 2000 : ℚ) * (865 * (u.norm : ℚ)) := by unfold M_term; exact mul_le_mul_of_nonneg_right hRc (by linarith)
    have hR2 : R ^ (28 + 6) * baseR ≤ (164571 / 2000 : ℚ) * 1000 := by unfold baseR; exact mul_le_mul_of_nonneg_right hRc6 (by norm_num)
    have hq7q : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
    have h1 : 0 ≤ ((q : ℚ) - 7) * (617 * ((q : ℚ) + 7) * (u.norm : ℚ) + 5624 * (u.norm : ℚ) + 617 * (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
      apply mul_nonneg (by linarith); nlinarith
    simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; exact ⟨le_trans hM1 (by linarith), le_trans hR2 (by linarith)⟩

theorem phiB_vecNeg_left (u v : Vec2) : phiB (vecNeg u) v = phiB u v := by
  unfold phiB phi1 phi2 phi3; rw [vecNeg_norm, vecNeg_dot_left, show 2 * -(u.dot v) = -(2 * u.dot v) by ring, abs_neg]

theorem nontermBucket_vecNeg_left (u v : Vec2) : NontermBucket (vecNeg u) v ↔ NontermBucket u v := by
  unfold NontermBucket; rw [vecNeg_norm, vecNeg_dot_left, show 2 * -(u.dot v) = -(2 * u.dot v) by ring, abs_neg]

theorem loopBudget_vecNeg_left {c : Nat} {u v : Vec2} (h : LoopBudget c (vecNeg u) v) : LoopBudget c u v := by
  unfold LoopBudget at h ⊢
  rw [vecNeg_norm, vecNeg_dot_left, show 2 * -(u.dot v) = -(2 * u.dot v) by ring, abs_neg, phiB_vecNeg_left, nontermBucket_vecNeg_left] at h
  exact h

theorem loop_step_budget {u v : Vec2} {q ssame : Int} {cnat crest : Nat}
    (hnu : 1 ≤ u.norm) (hlt : u.norm < v.norm)
    (hv'_pos : 1 ≤ (v.subMul q u).norm)
    (hv'_lt : (v.subMul q u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
    (hd2'_sign : 2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)|)
    (hq2_dpos : q = 2 → 1 ≤ |2 * u.dot (v.subMul q u)|)
    (hd2_bucket : (q = 2 → |2 * u.dot v| < 5 * u.norm) ∧
                  (q = 3 → 5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm) ∧
                  (4 ≤ q → 7 * u.norm ≤ |2 * u.dot v|))
    (hcond : MainCond q ssame cnat)
    (hrest : LoopBudget crest (v.subMul q u) u) :
    LoopBudget (cnat + crest) u v := by
  set v' := v.subMul q u
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hnu2 : 2 ≤ u.norm := by omega
  have hq2 : 2 ≤ q := by
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq7, _, _⟩ | ⟨hq7, _, _⟩ <;> omega
  have hss : ssame = 1 ∨ ssame = -1 := by
    rcases hcond with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  have hd2_eq : |2 * u.dot v| = 2 * q * u.norm + ssame * |2 * u.dot v'| := by
    have h2 := d2_subMul u v q
    have hpos : 0 ≤ 2 * u.dot v := by
      rcases hss with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    rw [abs_of_nonneg hpos]; dsimp only [v'] at h2 ⊢; linarith
  have hnb : NontermBucket u v := by
    have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
      have h1 := Vec2.norm_subMul u v q
      have h2 := d2_subMul u v q
      have h3 : 2 * u.dot v - q * u.norm = ssame * |2 * u.dot v'| + q * u.norm := by dsimp only [v'] at h2 ⊢; linarith
      dsimp only [v'] at h1 ⊢; rw [h1, h3]; ring
    rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩
    · have hd1 := hq2_dpos rfl; have hb := hd2_bucket.1 rfl; left; refine ⟨by omega, hb, by omega⟩
    · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; right; left; refine ⟨hb1, hb2, by omega⟩
    · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; right; left; refine ⟨hb1, hb2, by omega⟩
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
    · right; right; exact hd2_bucket.2.2 (by omega)
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hnb⟩)))))))
  obtain ⟨hM, hR6⟩ := phi_step_term_bounds hnu2 hv'_pos hd2'_le hd2'_sign hq2_dpos hd2_bucket hcond
  rcases hrest with ht1 | ht2 | ht3 | ht4 | ht5 | ht6 | ht7 | ht8 | ⟨hphi_r, hnb_r⟩
  · rcases ht1 with ⟨rfl, hlt5⟩
    exact hR6
  · have hu3 : 3 ≤ u.norm := by
      rcases ht2 with ⟨_, h2, h3⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inl ht2))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · have hu3 : 3 ≤ u.norm := by
      rcases ht3 with ⟨_, h2, h5, hn⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inr (Or.inl ht3)))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · have hu3 : 3 ≤ u.norm := by
      rcases ht4 with ⟨_, h6, hn⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inr (Or.inr (Or.inl ht4))))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · have hu3 : 3 ≤ u.norm := by
      rcases ht5 with ⟨_, h7, hn⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht5)))))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · have hu3 : 3 ≤ u.norm := by
      rcases ht6 with ⟨_, h9, hn⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht6))))))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · have hu3 : 3 ≤ u.norm := by
      rcases ht7 with ⟨_, h11, hn⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht7)))))))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · have hu3 : 3 ≤ u.norm := by
      rcases ht8 with ⟨_, h37⟩; omega
    have ht := term_ge3_le_M_term hv'_pos hv'_lt (by rw [hcomm]; exact hd2'_le) hu3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht8)))))))
    rw [pow_add, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hM
  · rw [pow_add, mul_assoc]
    have hstep : R ^ cnat * phiB v' u ≤ phiB u v := by
      have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
        have h1 := Vec2.norm_subMul u v q
        have h2 := d2_subMul u v q
        have h3 : 2 * u.dot v - q * u.norm = ssame * |2 * u.dot v'| + q * u.norm := by dsimp only [v'] at h2 ⊢; linarith
        dsimp only [v'] at h1 ⊢; rw [h1, h3]; ring
      have hNq : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
      have hyq : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
      have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
      have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
      have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
      have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
      have hdq : ((|2 * u.dot v| : Int) : ℚ) = 2 * (q : ℚ) * (u.norm : ℚ) + (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hd2_eq
      have hbk_next :
          (phiB v' u = 900 * (u.norm : ℚ) - 500 * (v'.norm : ℚ) + 0 * ((|2 * u.dot v'| : Int) : ℚ) ∧
            4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) ∨
          (phiB v' u = 907 * (u.norm : ℚ) + 0 * (v'.norm : ℚ) + 0 * ((|2 * u.dot v'| : Int) : ℚ) ∧
            5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) ∨
          (phiB v' u = 617 * (u.norm : ℚ) - 15000 * (v'.norm : ℚ) + 2812 * ((|2 * u.dot v'| : Int) : ℚ) ∧
            7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ)) := by
        rcases hnb_r with ⟨a, b, d⟩ | ⟨a, b, d⟩ | a
        · unfold phiB; rw [if_pos b]; unfold phi1; rw [hcomm] at a b d ⊢
          exact Or.inl ⟨rfl, by exact_mod_cast le_of_lt a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩
        · unfold phiB; rw [if_neg (by omega), if_pos b]; unfold phi2; rw [hcomm] at a b d ⊢
          exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩)
        · unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3; rw [hcomm] at a ⊢
          exact Or.inr (Or.inr ⟨rfl, by exact_mod_cast a⟩)
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩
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
        have hq7q : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
        have h1 : 0 ≤ ((q : ℚ) - 7) * (617 * ((q : ℚ) + 7) * (u.norm : ℚ) + 5624 * (u.norm : ℚ) + 617 * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_7_p hNq hyq hDq hDNq hcs hbk_next
        have hq7q : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
        have h1 : 0 ≤ ((q : ℚ) - 7) * (617 * ((q : ℚ) + 7) * (u.norm : ℚ) + 5624 * (u.norm : ℚ) + 617 * (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
    exact le_trans (mul_le_mul_of_nonneg_left hphi_r (pow_nonneg (le_of_lt R_pos) cnat)) hstep

theorem r0_bound_cycles {u v : Vec2} {q : Int} {c0 crest : Nat}
    (hnu : 1 ≤ u.norm) (huv : u.norm ≤ v.norm) (hnv_max : v.norm ≤ 2 * 131071^2)
    (hv'_pos : 1 ≤ (v.subMul q u).norm)
    (hv'_lt : (v.subMul q u).norm < u.norm)
    (hd2'_le : |2 * u.dot (v.subMul q u)| ≤ u.norm)
    (ssame : Int) (hsame_eq : ssame = 1 ∨ ssame = -1)
    (hd2'_sign : 2 * u.dot (v.subMul q u) = ssame * |2 * u.dot (v.subMul q u)|)
    (hcond : R0Cond q ssame c0)
    (hrest : LoopBudget crest (v.subMul q u) u) :
    c0 + crest ≤ 193 := by
  set v' := v.subMul q u
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hc0_le32 : c0 ≤ 32 := by
    rcases hcond with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  rcases hrest with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
    ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨hphi_r, hnb_r⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * |2 * u.dot v'| := by
      have h1 := Vec2.norm_subMul u v q
      have h2 := d2_subMul u v q
      have h3 : 2 * u.dot v - q * u.norm = ssame * |2 * u.dot v'| + q * u.norm := by dsimp only [v'] at h2 ⊢; linarith
      dsimp only [v'] at h1 ⊢; rw [h1, h3]; ring
    have hNq : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
    have hyq : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
    have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
    have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
    have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
    have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
    have hbk_next :
        (phiB v' u = 900 * (u.norm : ℚ) - 500 * (v'.norm : ℚ) + 0 * ((|2 * u.dot v'| : Int) : ℚ) ∧
          4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) ∨
        (phiB v' u = 907 * (u.norm : ℚ) + 0 * (v'.norm : ℚ) + 0 * ((|2 * u.dot v'| : Int) : ℚ) ∧
          5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) ∨
        (phiB v' u = 617 * (u.norm : ℚ) - 15000 * (v'.norm : ℚ) + 2812 * ((|2 * u.dot v'| : Int) : ℚ) ∧
          7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ)) := by
      rcases hnb_r with ⟨a, b, d⟩ | ⟨a, b, d⟩ | a
      · unfold phiB; rw [if_pos b]; unfold phi1; rw [hcomm] at a b d ⊢
        exact Or.inl ⟨rfl, by exact_mod_cast le_of_lt a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩
      · unfold phiB; rw [if_neg (by omega), if_pos b]; unfold phi2; rw [hcomm] at a b d ⊢
        exact Or.inr (Or.inl ⟨rfl, by exact_mod_cast a, by exact_mod_cast le_of_lt b, by exact_mod_cast le_of_lt d⟩)
      · unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3; rw [hcomm] at a ⊢
        exact Or.inr (Or.inr ⟨rfl, by exact_mod_cast a⟩)
    have hr0 : R ^ c0 * phiB v' u ≤ M_init * R ^ 8 * (v.norm : ℚ) := by
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩ | ⟨hq7, rfl, rfl⟩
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
        have hq7q : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
        have h1 : 0 ≤ ((q : ℚ) - 7) * (((q : ℚ) + 7) * (u.norm : ℚ) + (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; positivity
        have hmono : M_init * R ^ 8 * (49 * (u.norm : ℚ) + (v'.norm : ℚ) + (7 * -1) * ((|2 * u.dot v'| : Int) : ℚ)) ≤ M_init * R ^ 8 * ((q : ℚ) ^ 2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (-1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hMR_nn; linarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
      · rw [hnvq]; have hm := r0_step_7_p hNq hyq hDq hDNq hcs hbk_next
        have hq7q : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
        have h1 : 0 ≤ ((q : ℚ) - 7) * (((q : ℚ) + 7) * (u.norm : ℚ) + (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_nonneg (by linarith); nlinarith
        have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; positivity
        have hmono : M_init * R ^ 8 * (49 * (u.norm : ℚ) + (v'.norm : ℚ) + (7 * 1) * ((|2 * u.dot v'| : Int) : ℚ)) ≤ M_init * R ^ 8 * ((q : ℚ) ^ 2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (1) * ((|2 * u.dot v'| : Int) : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ hMR_nn; linarith
        simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one]; linarith
    have htot : R ^ (c0 + crest) * baseR ≤ M_init * R ^ 8 * (2 * 131071^2 : ℚ) := by
      have h1 : R ^ (c0 + crest) * baseR ≤ R ^ c0 * phiB v' u := by
        rw [pow_add, mul_assoc]; exact mul_le_mul_of_nonneg_left hphi_r (pow_nonneg (le_of_lt R_pos) c0)
      have h2 : (v.norm : ℚ) ≤ (2 * 131071^2 : ℚ) := by exact_mod_cast hnv_max
      have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 8 := by unfold M_init R; positivity
      exact le_trans (le_trans h1 hr0) (mul_le_mul_of_nonneg_left h2 hMR_nn)
    have hstrict : M_init * R ^ 8 * (2 * 131071^2 : ℚ) < R ^ 194 * baseR := by
      have h1 : M_init * (2 * 131071^2 : ℚ) < R ^ 186 * baseR := by unfold M_init R baseR; norm_num
      have hR8 : (0 : ℚ) < R ^ 8 := pow_pos R_pos 8
      have hmul := mul_lt_mul_of_pos_right h1 hR8
      have hpow : R ^ 186 * baseR * R ^ 8 = R ^ 194 * baseR := by rw [show (194 : Nat) = 186 + 8 by decide, pow_add]; ring
      linarith
    by_contra hgt
    have h194 : 194 ≤ c0 + crest := by omega
    have hpow_le : R ^ 194 * baseR ≤ R ^ (c0 + crest) * baseR :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ R_ge_one h194) (le_of_lt baseR_pos)
    linarith

end HermiteSVP.Mid2S
