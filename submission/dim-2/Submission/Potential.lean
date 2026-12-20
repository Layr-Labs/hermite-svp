import Submission.Gauss

namespace HermiteSVP.Fast244

open HermiteSVP.Gauss35

def R : ℚ := 5681 / 5000
def baseR : ℚ := 1000
def M_init : ℚ := 870

lemma R_pos : (0 : ℚ) < R := by unfold R; norm_num
lemma R_ge_one : (1 : ℚ) ≤ R := by unfold R; norm_num
lemma baseR_pos : (0 : ℚ) < baseR := by unfold baseR; norm_num

def phi1 (u v : Vec2) : ℚ := 1000 * (v.norm : ℚ) - 264 * (u.norm : ℚ) - 25 * ((|2 * u.dot v| : Int) : ℚ)
def phi2 (u v : Vec2) : ℚ := 1110 * (v.norm : ℚ) - 490 * (u.norm : ℚ) - 45 * ((|2 * u.dot v| : Int) : ℚ)
def phi3 (u v : Vec2) : ℚ := 638 * (v.norm : ℚ) - 5417 * (u.norm : ℚ) + 1424 * ((|2 * u.dot v| : Int) : ℚ)

def phiB (u v : Vec2) : ℚ :=
  if |2 * u.dot v| < 5 * u.norm then phi1 u v
  else if |2 * u.dot v| < 7 * u.norm then phi2 u v
  else phi3 u v

def NontermBucket (u v : Vec2) : Prop :=
  (4 * u.norm < |2 * u.dot v| ∧ |2 * u.dot v| < 5 * u.norm ∧ v.norm < 2 * |2 * u.dot v| - 3 * u.norm) ∨
  (5 * u.norm ≤ |2 * u.dot v| ∧ |2 * u.dot v| < 7 * u.norm ∧ v.norm < 3 * |2 * u.dot v| - 8 * u.norm) ∨
  (7 * u.norm ≤ |2 * u.dot v|)

def LoopBudget (c : Nat) (u v : Vec2) : Prop :=
  (c = 5 ∧ |2 * u.dot v| ≤ 3 * u.norm) ∨
  (c = 8 ∧ 3 * u.norm < |2 * u.dot v| ∧ u.norm ≤ v.norm - 2 * (|2 * u.dot v| - 2 * u.norm)) ∨
  (c ≤ 12 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
  (c = 11 ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
  (c = 11 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
  (c = 15 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
  (c = 21 ∧ 31 * u.norm ≤ v.norm) ∨
  (R ^ c * baseR ≤ phiB u v ∧ NontermBucket u v)

def roundPos (d2 nu : Int) : Int := ((d2 + nu) / 2) / nu

theorem roundPos_rem_bound {d2 nu : Int} (hd2 : 0 ≤ d2) (heven : 2 ∣ d2) (hnu : 0 < nu) :
    |d2 - 2 * roundPos d2 nu * nu| ≤ nu := by
  obtain ⟨dot, rfl⟩ := heven; unfold roundPos
  have h1 : (2 * dot + nu) / 2 = dot + nu / 2 := by omega
  rw [h1]; set q := (dot + nu / 2) / nu; set r := (dot + nu / 2) % nu
  have hdiv : nu * q + r = dot + nu / 2 := Int.mul_ediv_add_emod (dot + nu / 2) nu
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < nu := Int.emod_lt_of_pos _ hnu
  rw [show 2 * q * nu = 2 * (nu * q) by ring, abs_le]; constructor <;> omega

theorem roundPos_ge {d2 nu k : Int} (hd2 : (2 * k - 1) * nu ≤ d2) (heven : 2 ∣ d2) (hnu : 0 < nu) :
    k ≤ roundPos d2 nu := by
  obtain ⟨dot, rfl⟩ := heven; unfold roundPos
  have h1 : (2 * dot + nu) / 2 = dot + nu / 2 := by omega
  rw [h1]
  have h2 : k * nu ≤ dot + nu / 2 := by nlinarith [show 2 * (nu / 2) ≥ nu - 1 by omega]
  have hdiv := Int.mul_ediv_add_emod (dot + nu / 2) nu
  have hr1 : (dot + nu / 2) % nu < nu := Int.emod_lt_of_pos _ hnu
  nlinarith

theorem norm_subMul_d2 (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - q * (2 * u.dot v - q * u.norm) := Vec2.norm_subMul u v q

theorem norm_subMul_pos (u v : Vec2) (q : Int) :
    (v.subMul (-q) u).norm = v.norm - q * (-(2 * u.dot v) - q * u.norm) := by rw [Vec2.norm_subMul]; ring

theorem d2_subMul (u v : Vec2) (q : Int) :
    2 * u.dot (v.subMul q u) = 2 * u.dot v - 2 * q * u.norm := by rw [Vec2.dot_subMul]; ring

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

theorem q2_sign_exit (u v : Vec2) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1)
    (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hd2_gt3 : 3 * u.norm < sgn * (2 * u.dot v))
    (hd2'_le0 : sgn * (2 * u.dot (v.subMul (sgn * 2) u)) ≤ 0) :
    |2 * u.dot (v.subMul (sgn * 2) u)| ≤ (v.subMul (sgn * 2) u).norm := by
  set v' := v.subMul (sgn * 2) u
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hd2_pos : 0 ≤ sgn * (2 * u.dot v) := by linarith [u.norm_nonneg]
  have hd2_le_nv : sgn * (2 * u.dot v) ≤ v.norm := by
    have h1 : |sgn * (2 * u.dot v)| = |2 * u.dot v| := by
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> decide, one_mul]
    rw [← abs_of_nonneg hd2_pos, h1]; exact hd2_nv
  have hd2' : sgn * (2 * u.dot v') = sgn * (2 * u.dot v) - 4 * u.norm := by
    dsimp only [v']; rw [d2_subMul]; nlinarith
  have hnv' : v'.norm = v.norm - 2 * (sgn * (2 * u.dot v) - 2 * u.norm) := by
    dsimp only [v']; rw [Vec2.norm_subMul]; nlinarith
  have habs : |2 * u.dot v'| = -(sgn * (2 * u.dot v')) := by
    have h1 : |sgn * (2 * u.dot v')| = |2 * u.dot v'| := by
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> decide, one_mul]
    rw [← h1, abs_of_nonpos hd2'_le0]
  rw [habs]; linarith

private lemma cs_q (u v : Vec2) : (((|2 * u.dot v| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v.norm : ℚ) := by
  have h1 : (2 * u.dot v)^2 ≤ 4 * u.norm * v.norm := by
    unfold Vec2.dot Vec2.norm; nlinarith [sq_nonneg (u.x * v.y - u.y * v.x)]
  have h2 : (|2 * u.dot v|)^2 ≤ 4 * u.norm * v.norm := by rwa [sq_abs]
  exact_mod_cast h2

private lemma cs_bound_5 {N y D : ℚ} (hN : 0 < N) (hD : 0 ≤ D) (h5 : 5 * y ≤ D) (hcs : D^2 ≤ 4 * N * y) :
    5 * D ≤ 4 * N := by
  by_cases h0 : D = 0
  · rw [h0]; linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm h0)
    nlinarith

private lemma cs_bound_7 {N y D : ℚ} (hN : 0 < N) (hD : 0 ≤ D) (h7 : 7 * y ≤ D) (hcs : D^2 ≤ 4 * N * y) :
    7 * D ≤ 4 * N := by
  by_cases h0 : D = 0
  · rw [h0]; linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm h0)
    nlinarith

private lemma amgm_tangent (t0 : ℚ) {N y D : ℚ} (hN : 0 < N) (hcs : D^2 ≤ 4 * N * y) :
    (t0 / 2) * D - (t0^2 / 4) * N ≤ y := by
  have hsq : 0 ≤ (t0 * N - D)^2 := sq_nonneg _
  nlinarith

def MainCond (q ssame : Int) (cnat : Nat) : Prop :=
  (q = 2 ∧ ssame = 1  ∧ cnat = 11) ∨
  (q = 3 ∧ ssame = -1 ∧ cnat = 15) ∨
  (q = 3 ∧ ssame = 1  ∧ cnat = 17) ∨
  (q = 4 ∧ ssame = -1 ∧ cnat = 15) ∨
  (q = 4 ∧ ssame = 1  ∧ cnat = 17) ∨
  (q = 5 ∧ ssame = -1 ∧ cnat = 19) ∨
  (q = 5 ∧ ssame = 1  ∧ cnat = 21) ∨
  (6 ≤ q ∧ ssame = -1 ∧ cnat = 26) ∨
  (6 ≤ q ∧ ssame = 1  ∧ cnat = 28)

def R0Cond (q ssame : Int) (c0 : Nat) : Prop :=
  (q = 1 ∧ ssame = 1  ∧ c0 = 9) ∨
  (q = 2 ∧ ssame = 1  ∧ c0 = 13) ∨
  (q = 2 ∧ ssame = -1 ∧ c0 = 15) ∨
  (q = 3 ∧ ssame = -1 ∧ c0 = 19) ∨
  (q = 3 ∧ ssame = 1  ∧ c0 = 21) ∨
  (q = 4 ∧ ssame = -1 ∧ c0 = 19) ∨
  (q = 4 ∧ ssame = 1  ∧ c0 = 21) ∨
  (q = 5 ∧ ssame = -1 ∧ c0 = 23) ∨
  (q = 5 ∧ ssame = 1  ∧ c0 = 25) ∨
  (6 ≤ q ∧ ssame = -1 ∧ c0 = 30) ∨
  (6 ≤ q ∧ ssame = 1  ∧ c0 = 32)

private lemma term_ge8_le_890 {u v : Vec2} {tc : Nat}
    (hnu : 1 ≤ u.norm) (hd2_nv : |2 * u.dot v| ≤ v.norm)
    (hterm :
      (tc = 8 ∧ 3 * u.norm < |2 * u.dot v| ∧ u.norm ≤ v.norm - 2 * (|2 * u.dot v| - 2 * u.norm)) ∨
      (tc ≤ 12 ∧ 2 ≤ u.norm ∧ 3 * u.norm < |2 * u.dot v|) ∨
      (tc = 11 ∧ 5 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 3 * (|2 * u.dot v| - 3 * u.norm)) ∨
      (tc = 11 ∧ 7 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 4 * (|2 * u.dot v| - 4 * u.norm)) ∨
      (tc = 15 ∧ 9 * u.norm ≤ |2 * u.dot v| ∧ u.norm ≤ v.norm - 5 * (|2 * u.dot v| - 5 * u.norm)) ∨
      (tc = 21 ∧ 31 * u.norm ≤ v.norm)) :
    R ^ tc * baseR ≤ 890 * (v.norm : ℚ) := by
  rcases hterm with ⟨rfl, h1, h2⟩ | ⟨hle12, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · have hv : (5 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (5 : Int) ≤ v.norm by omega)
    have hR : R ^ 8 * baseR ≤ 890 * 5 := by unfold R baseR; norm_num
    linarith
  · have hv : (7 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (7 : Int) ≤ v.norm by omega)
    have hpow : R ^ tc ≤ R ^ 12 := pow_le_pow_right₀ R_ge_one hle12
    have hR : R ^ 12 * baseR ≤ 890 * 7 := by unfold R baseR; norm_num
    have hm : R ^ tc * baseR ≤ R ^ 12 * baseR := mul_le_mul_of_nonneg_right hpow (le_of_lt baseR_pos)
    linarith
  · have hv : (7 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (7 : Int) ≤ v.norm by omega)
    have hR : R ^ 11 * baseR ≤ 890 * 7 := by unfold R baseR; norm_num
    linarith
  · have hv : (13 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (13 : Int) ≤ v.norm by omega)
    have hR : R ^ 11 * baseR ≤ 890 * 13 := by unfold R baseR; norm_num
    linarith
  · have hv : (19 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (19 : Int) ≤ v.norm by omega)
    have hR : R ^ 15 * baseR ≤ 890 * 19 := by unfold R baseR; norm_num
    linarith
  · have hv : (31 : ℚ) ≤ (v.norm : ℚ) := by exact_mod_cast (show (31 : Int) ≤ v.norm by omega)
    have hR : R ^ 21 * baseR ≤ 890 * 31 := by unfold R baseR; norm_num
    linarith

private lemma main_step_2_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 2^2 * N + y + 2 * (1) * D
    let d_old := 2 * 2 * N + (1) * D
    let phi_old := (1000) * nv_old + (-264) * N + (-25) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 11 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 11 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 11 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 11 = 198917357865447150594059236752536566174481 / 48828125000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (43 / 200) hNp hcs; norm_num at htg; linarith

private lemma main_step_3_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 3^2 * N + y + 3 * (-1) * D
    let d_old := 2 * 3 * N + (-1) * D
    let phi_old := (1110) * nv_old + (-490) * N + (-45) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 15 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 15 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 15 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 15 = 207191454480157723917084593155419893332352649482506997201 / 30517578125000000000000000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have htg := amgm_tangent 1 hNp hcs; norm_num at htg; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; have htg := amgm_tangent (4 / 5) hNp hcs; norm_num at htg; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (323 / 1000) hNp hcs; norm_num at htg; linarith

private lemma main_step_3_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 3^2 * N + y + 3 * (1) * D
    let d_old := 2 * 3 * N + (1) * D
    let phi_old := (1110) * nv_old + (-490) * N + (-45) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 17 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 17 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 17 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 17 = 6686847483134989624003971976280257492053842977115204508492742961 / 762939453125000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (133 / 1000) hNp hcs; norm_num at htg; linarith

private lemma main_step_4_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 4^2 * N + y + 4 * (-1) * D
    let d_old := 2 * 4 * N + (-1) * D
    let phi_old := (638) * nv_old + (-5417) * N + (1424) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 15 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 15 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 15 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 15 = 207191454480157723917084593155419893332352649482506997201 / 30517578125000000000000000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma main_step_4_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 4^2 * N + y + 4 * (1) * D
    let d_old := 2 * 4 * N + (1) * D
    let phi_old := (638) * nv_old + (-5417) * N + (1424) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 17 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 17 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 17 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 17 = 6686847483134989624003971976280257492053842977115204508492742961 / 762939453125000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma main_step_5_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 5^2 * N + y + 5 * (-1) * D
    let d_old := 2 * 5 * N + (-1) * D
    let phi_old := (638) * nv_old + (-5417) * N + (1424) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 19 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 19 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 19 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 19 = 215809717514150185862584054613166699317005127374944579773217256557746321 / 19073486328125000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma main_step_5_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 5^2 * N + y + 5 * (1) * D
    let d_old := 2 * 5 * N + (1) * D
    let phi_old := (638) * nv_old + (-5417) * N + (1424) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 21 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 21 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 21 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 21 = 6964991244529197216634616620996289506915886716673518755846247939220387462583281 / 476837158203125000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [phi_old, nv_old, d_old]; rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma main_step_6_neg {N y D : ℚ} {q : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hq : 6 ≤ q) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := q^2 * N + y + q * (-1) * D
    let d_old := 2 * q * N + (-1) * D
    let phi_old := (638) * nv_old + (-5417) * N + (1424) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 26 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 26 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 26 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 26 = 41213976697492037292013385440554533187037546986167192290496510088583107222969913814969455144627681 / 1490116119384765625000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hmono : (638 * (6^2 * N + y + 6 * (-1) * D) - 5417 * N + 1424 * (2 * 6 * N + (-1) * D)) ≤ phi_old := by
    dsimp only [phi_old, nv_old, d_old]
    have h1 : 0 ≤ (q - 6) * (638 * (q + 6) * N + 2848 * N + 638 * (-1) * D) := by
      apply mul_nonneg (by linarith); nlinarith
    linarith
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · rw [hRc]; linarith
  · rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (51 / 200) hNp hcs; norm_num at htg; linarith

private lemma main_step_6_pos {N y D : ℚ} {q : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hq : 6 ≤ q) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := q^2 * N + y + q * (1) * D
    let d_old := 2 * q * N + (1) * D
    let phi_old := (638) * nv_old + (-5417) * N + (1424) * d_old
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 28 * (1000 * N - 264 * y - 25 * D) ≤ phi_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 28 * (1110 * N - 490 * y - 45 * D) ≤ phi_old) ∧
    (7 * y ≤ D → R ^ 28 * (638 * N - 5417 * y + 1424 * D) ≤ phi_old) := by
  intro nv_old d_old phi_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 28 = 1330130033794427310965527210509336711545018089457830270024526937933020031151504708654922417637934210578241 / 37252902984619140625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hmono : (638 * (6^2 * N + y + 6 * (1) * D) - 5417 * N + 1424 * (2 * 6 * N + (1) * D)) ≤ phi_old := by
    dsimp only [phi_old, nv_old, d_old]
    have h1 : 0 ≤ (q - 6) * (638 * (q + 6) * N + 2848 * N + 638 * (1) * D) := by
      apply mul_nonneg (by linarith); nlinarith
    linarith
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · rw [hRc]; linarith
  · rw [hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · rw [hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (389 / 1000) hNp hcs; norm_num at htg; linarith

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
    R ^ cnat * (890 * (u.norm : ℚ)) ≤ phiB u v ∧ R ^ (cnat + 5) * baseR ≤ phiB u v := by
  set v' := v.subMul (sgn * q) u
  set D := |2 * u.dot v'|
  have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := by
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩ <;> omega
  have hnv : v.norm = q^2 * u.norm + v'.norm + q * ssame * D := by
    have h1 := Vec2.norm_subMul u v (sgn * q)
    have h2 := d2_subMul u v (sgn * q)
    have h3 : (sgn * q) * (2 * u.dot v - (sgn * q) * u.norm) = q * (sgn * (2 * u.dot v') + q * u.norm) := by
      dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
    dsimp only [v'] at h1 ⊢; rw [h1, h3, hd2'_sign]; ring
  have hd_old : |2 * u.dot v| = 2 * q * u.norm + ssame * D := by
    have h2 := d2_subMul u v (sgn * q)
    have h3 : sgn * (2 * u.dot v) = 2 * q * u.norm + ssame * D := by
      have h4 : sgn * (2 * u.dot v') = sgn * (2 * u.dot v) - 2 * q * u.norm := by
        dsimp only [v']; rw [h2]; rcases hsgn with rfl | rfl <;> ring
      linarith
    have h1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> decide
    have hpos : 0 ≤ 2 * q * u.norm + ssame * D := by rcases hsame_eq with rfl | rfl <;> nlinarith [abs_nonneg (2 * u.dot v')]
    rw [show |2 * u.dot v| = |sgn * (2 * u.dot v)| by rw [abs_mul sgn, h1, one_mul], h3, abs_of_nonneg hpos]
  have hNq : (2 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
  have hyq : (1 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast hv'_pos
  have hDq0 : (0 : ℚ) ≤ (D : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
  have hDqN : (D : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
  have hcs : (D : ℚ)^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := by
    simpa only [D] using cs_q u v'
  have htg1 := amgm_tangent 1 (by linarith : (0 : ℚ) < (u.norm : ℚ)) hcs
  have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * (D : ℚ) := by exact_mod_cast hnv
  have hdq : ((|2 * u.dot v| : Int) : ℚ) = 2 * (q : ℚ) * (u.norm : ℚ) + (ssame : ℚ) * (D : ℚ) := by exact_mod_cast hd_old
  rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩
  · -- q=2, sgn=1, c=11
    have hb : |2 * u.dot v| < 5 * u.norm := hd2_bucket.1 rfl
    have hD1 : (1 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hq2_dpos rfl
    unfold phiB; rw [if_pos hb]; unfold phi1
    have hR1 : R ^ 11 = 198917357865447150594059236752536566174481 / 48828125000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (11 + 5) * baseR = 1177054652901776029572957573715940414021095401710122251098881 / 152587890625000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=3, sgn=-1, c=15
    obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl
    unfold phiB; rw [if_neg (by omega), if_pos hb2]; unfold phi2
    have hR1 : R ^ 15 = 207191454480157723917084593155419893332352649482506997201 / 30517578125000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (15 + 5) * baseR = 1226015005197887205885340014257400018819906128617060157691647234504556849601 / 95367431640625000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=3, sgn=1, c=17
    obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl
    unfold phiB; rw [if_neg (by omega), if_pos hb2]; unfold phi2
    have hR1 : R ^ 17 = 6686847483134989624003971976280257492053842977115204508492742961 / 762939453125000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (17 + 5) * baseR = 39568115260170369387701257023879920688789152437422260051962534542711021174935619361 / 2384185791015625000000000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=4, sgn=-1, c=15
    have hb : 7 * u.norm ≤ |2 * u.dot v| := hd2_bucket.2.2 (by omega)
    unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 15 = 207191454480157723917084593155419893332352649482506997201 / 30517578125000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (15 + 5) * baseR = 1226015005197887205885340014257400018819906128617060157691647234504556849601 / 95367431640625000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=4, sgn=1, c=17
    have hb : 7 * u.norm ≤ |2 * u.dot v| := hd2_bucket.2.2 (by omega)
    unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 17 = 6686847483134989624003971976280257492053842977115204508492742961 / 762939453125000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (17 + 5) * baseR = 39568115260170369387701257023879920688789152437422260051962534542711021174935619361 / 2384185791015625000000000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=5, sgn=-1, c=19
    have hb : 7 * u.norm ≤ |2 * u.dot v| := hd2_bucket.2.2 (by omega)
    unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 19 = 215809717514150185862584054613166699317005127374944579773217256557746321 / 19073486328125000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (19 + 5) * baseR = 1277011895127191320900386708588271853008936485157933476996886420785699789465811369643886721 / 59604644775390625000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=5, sgn=1, c=21
    have hb : 7 * u.norm ≤ |2 * u.dot v| := hd2_bucket.2.2 (by omega)
    unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 21 = 6964991244529197216634616620996289506915886716673518755846247939220387462583281 / 476837158203125000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (21 + 5) * baseR = 41213976697492037292013385440554533187037546986167192290496510088583107222969913814969455144627681 / 1490116119384765625000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    rw [hnvq, hdq, hR1, hR2]; push_cast; constructor <;> linarith
  · -- q=6, sgn=-1, c=26
    have hb : 7 * u.norm ≤ |2 * u.dot v| := hd2_bucket.2.2 (by omega)
    unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 26 = 41213976697492037292013385440554533187037546986167192290496510088583107222969913814969455144627681 / 1490116119384765625000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (26 + 5) * baseR = 243875665537356177812898887272369095987858503754443278125467761353473767886120113080377937854189188910104593841232081 / 4656612873077392578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    have hqq : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq6
    have hmono : (638 * (6^2 * (u.norm : ℚ) + (v'.norm : ℚ) + 6 * (-1) * (D : ℚ)) - 5417 * (u.norm : ℚ) + 1424 * (2 * 6 * (u.norm : ℚ) + (-1) * (D : ℚ))) ≤ 638 * (v.norm : ℚ) - 5417 * (u.norm : ℚ) + 1424 * ((|2 * u.dot v| : Int) : ℚ) := by
      rw [hnvq, hdq]
      have h1 : 0 ≤ ((q : ℚ) - 6) * (638 * ((q : ℚ) + 6) * (u.norm : ℚ) + 2848 * (u.norm : ℚ) + 638 * (-1) * (D : ℚ)) := by
        apply mul_nonneg (by linarith); nlinarith
      push_cast; linarith
    rw [hR1, hR2]; constructor <;> linarith
  · -- q=6, sgn=1, c=28
    have hb : 7 * u.norm ≤ |2 * u.dot v| := hd2_bucket.2.2 (by omega)
    unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3
    have hR1 : R ^ 28 = 1330130033794427310965527210509336711545018089457830270024526937933020031151504708654922417637934210578241 / 37252902984619140625000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
    have hR2 : R ^ (28 + 5) * baseR = 7870784943268569854607001404994382107698204251988505046277874543127048904526115746849091355978954731668566146633996127726641 / 116415321826934814453125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R baseR; norm_num
    have hqq : (6 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq6
    have hmono : (638 * (6^2 * (u.norm : ℚ) + (v'.norm : ℚ) + 6 * (1) * (D : ℚ)) - 5417 * (u.norm : ℚ) + 1424 * (2 * 6 * (u.norm : ℚ) + (1) * (D : ℚ))) ≤ 638 * (v.norm : ℚ) - 5417 * (u.norm : ℚ) + 1424 * ((|2 * u.dot v| : Int) : ℚ) := by
      rw [hnvq, hdq]
      have h1 : 0 ≤ ((q : ℚ) - 6) * (638 * ((q : ℚ) + 6) * (u.norm : ℚ) + 2848 * (u.norm : ℚ) + 638 * (1) * (D : ℚ)) := by
        apply mul_nonneg (by linarith); nlinarith
      push_cast; linarith
    rw [hR1, hR2]; constructor <;> linarith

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
    rcases hcond with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩ <;> omega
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
    rcases hcond with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ |
      ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hq6, _, _⟩ | ⟨hq6, _, _⟩
    · have h1 := hq2_dpos rfl; have h2 := hd2_bucket.1 rfl
      exact Or.inl ⟨by linarith, h2, by linarith⟩
    · obtain ⟨h1, h2⟩ := hd2_bucket.2.1 rfl
      exact Or.inr (Or.inl ⟨h1, h2, by linarith⟩)
    · obtain ⟨h1, h2⟩ := hd2_bucket.2.1 rfl
      exact Or.inr (Or.inl ⟨h1, h2, by linarith⟩)
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
    · exact Or.inr (Or.inr (hd2_bucket.2.2 (by omega)))
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, hnb_old⟩))))))
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hd2'_comm : |2 * v'.dot u| ≤ u.norm := by rw [hcomm]; exact hd2'_le
  rcases hrest with ⟨rfl, _⟩ | h8 | h12 | h11a | h11b | h15 | h21 | ⟨hphi_r, hnb_r⟩
  · exact (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).2
  · have ht := term_ge8_le_890 hv'_pos hd2'_comm (Or.inl h8)
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_890 hv'_pos hd2'_comm (Or.inr (Or.inl h12))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_890 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inl h11a)))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_890 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inl h11b))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_890 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15)))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · have ht := term_ge8_le_890 hv'_pos hd2'_comm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h21)))))
    have hs := (phi_step_term_bounds hsgn hnu2 hv'_pos hd2'_le ssame hsame_eq hd2'_sign hq2_dpos hcond hd2_bucket).1
    rw [pow_add, mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left ht (pow_nonneg (le_of_lt R_pos) cnat)) hs
  · -- Nonterminal -> nonterminal contraction
    rw [pow_add, mul_assoc]
    have hstep : R ^ cnat * phiB v' u ≤ phiB u v := by
      have hNq : (1 : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hnu
      have hyq : (0 : ℚ) ≤ (v'.norm : ℚ) := by exact_mod_cast v'.norm_nonneg
      have hDq : (0 : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast abs_nonneg (2 * u.dot v')
      have hDNq : ((|2 * u.dot v'| : Int) : ℚ) ≤ (u.norm : ℚ) := by exact_mod_cast hd2'_le
      have hcs : (((|2 * u.dot v'| : Int) : ℚ))^2 ≤ 4 * (u.norm : ℚ) * (v'.norm : ℚ) := cs_q u v'
      have hnvq : (v.norm : ℚ) = (q : ℚ)^2 * (u.norm : ℚ) + (v'.norm : ℚ) + (q : ℚ) * (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hnv
      have hdq : ((|2 * u.dot v| : Int) : ℚ) = 2 * (q : ℚ) * (u.norm : ℚ) + (ssame : ℚ) * ((|2 * u.dot v'| : Int) : ℚ) := by exact_mod_cast hd_old
      have hnb_q : (4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) ∨
                   (5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) ∨
                   (7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ)) := by
        rcases hnb_r with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h1
        · rw [hcomm] at h1 h2 h3; exact Or.inl ⟨by exact_mod_cast le_of_lt h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩
        · rw [hcomm] at h1 h2 h3; exact Or.inr (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩)
        · rw [hcomm] at h1; exact Or.inr (Or.inr (by exact_mod_cast h1))
      have hphi_split : ∀ (target : ℚ),
          ((4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) → R ^ cnat * (1000 * (u.norm : ℚ) - 264 * (v'.norm : ℚ) - 25 * ((|2 * u.dot v'| : Int) : ℚ)) ≤ target) →
          ((5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) → R ^ cnat * (1110 * (u.norm : ℚ) - 490 * (v'.norm : ℚ) - 45 * ((|2 * u.dot v'| : Int) : ℚ)) ≤ target) →
          (7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) → R ^ cnat * (638 * (u.norm : ℚ) - 5417 * (v'.norm : ℚ) + 1424 * ((|2 * u.dot v'| : Int) : ℚ)) ≤ target) →
          R ^ cnat * phiB v' u ≤ target := by
        intro target h1 h2 h3
        rcases hnb_r with ⟨a, b, d⟩ | ⟨a, b, d⟩ | a
        · unfold phiB; rw [if_pos b]; unfold phi1; rw [hcomm]; exact h1 ⟨by rw [hcomm] at a; exact_mod_cast le_of_lt a, by rw [hcomm] at b; exact_mod_cast le_of_lt b, by rw [hcomm] at d; exact_mod_cast le_of_lt d⟩
        · unfold phiB; rw [if_neg (by omega), if_pos b]; unfold phi2; rw [hcomm]; exact h2 ⟨by rw [hcomm] at a; exact_mod_cast a, by rw [hcomm] at b; exact_mod_cast le_of_lt b, by rw [hcomm] at d; exact_mod_cast le_of_lt d⟩
        · unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3; rw [hcomm]; exact h3 (by rw [hcomm] at a; exact_mod_cast a)
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩
      · have hb := hd2_bucket.1 rfl; rw [show phiB u v = phi1 u v by unfold phiB; rw [if_pos hb]]; unfold phi1; rw [hnvq, hdq]
        have hm := main_step_2_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; rw [show phiB u v = phi2 u v by unfold phiB; rw [if_neg (by omega), if_pos hb2]]; unfold phi2; rw [hnvq, hdq]
        have hm := main_step_3_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · obtain ⟨hb1, hb2⟩ := hd2_bucket.2.1 rfl; rw [show phiB u v = phi2 u v by unfold phiB; rw [if_neg (by omega), if_pos hb2]]; unfold phi2; rw [hnvq, hdq]
        have hm := main_step_3_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_4_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_4_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_5_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_5_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_6_neg (q := (q : ℚ)) hNq hyq hDq hDNq hcs (by exact_mod_cast hq6) hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · have hb := hd2_bucket.2.2 (by omega); rw [show phiB u v = phi3 u v by unfold phiB; rw [if_neg (by omega), if_neg (by omega)]]; unfold phi3; rw [hnvq, hdq]
        have hm := main_step_6_pos (q := (q : ℚ)) hNq hyq hDq hDNq hcs (by exact_mod_cast hq6) hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
    exact le_trans (mul_le_mul_of_nonneg_left hphi_r (pow_nonneg (le_of_lt R_pos) cnat)) hstep

private lemma r0_step_1_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 1^2 * N + y + 1 * (1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 9 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 9 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 9 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 9 = 6163439019872742770638328664345521 / 1953125000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (51 / 1000) hNp hcs; norm_num at htg; linarith

private lemma r0_step_2_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 2^2 * N + y + 2 * (1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 13 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 13 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 13 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 13 = 6419811266500911496403675826793781280475884093041 / 1220703125000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_2_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 2^2 * N + y + 2 * (-1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 15 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 15 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 15 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 15 = 207191454480157723917084593155419893332352649482506997201 / 30517578125000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; have htg := amgm_tangent 1 hNp hcs; norm_num at htg; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; have htg := amgm_tangent (4 / 5) hNp hcs; norm_num at htg; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; have htg := amgm_tangent (221 / 1000) hNp hcs; norm_num at htg; linarith

private lemma r0_step_3_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 3^2 * N + y + 3 * (-1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 19 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 19 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 19 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 19 = 215809717514150185862584054613166699317005127374944579773217256557746321 / 19073486328125000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_3_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 3^2 * N + y + 3 * (1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 21 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 21 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 21 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 21 = 6964991244529197216634616620996289506915886716673518755846247939220387462583281 / 476837158203125000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_4_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 4^2 * N + y + 4 * (-1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 19 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 19 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 19 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 19 = 215809717514150185862584054613166699317005127374944579773217256557746321 / 19073486328125000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_4_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 4^2 * N + y + 4 * (1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 21 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 21 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 21 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 21 = 6964991244529197216634616620996289506915886716673518755846247939220387462583281 / 476837158203125000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_5_neg {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 5^2 * N + y + 5 * (-1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 23 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 23 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 23 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 23 = 224786462793027868491530841152661829433011174996995859355199158737141311294809253589841 / 11920928955078125000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_5_pos {N y D : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := 5^2 * N + y + 5 * (1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 25 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 25 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 25 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 25 = 7254704576217573894035096891489972396943768172182220082819311756483560503955274390946920462001 / 298023223876953125000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · dsimp only [nv_old]; rw [hMR9, hRc]; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · dsimp only [nv_old]; rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_6_neg {N y D : ℚ} {q : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hq : 6 ≤ q) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := q^2 * N + y + q * (-1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 30 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 30 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 30 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 30 = 42928298809603270165974104430975021296929854559838633713337046532912122493596217757503597580388873245925821834401 / 931322574615478515625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  have hmono : (6^2 * N + y + 6 * (-1) * D) ≤ nv_old := by
    dsimp only [nv_old]
    have h1 : 0 ≤ (q - 6) * ((q + 6) * N + (-1) * D) := by
      apply mul_nonneg (by linarith); nlinarith
    linarith
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · rw [hMR9, hRc]; linarith
  · rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

private lemma r0_step_6_pos {N y D : ℚ} {q : ℚ} (hN : 1 ≤ N) (hy : 0 ≤ y) (hD : 0 ≤ D) (hDN : D ≤ N) (hcs : D^2 ≤ 4 * N * y) (hq : 6 ≤ q) (hnb : (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y) ∨ (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y) ∨ (7 * y ≤ D)) :
    let nv_old := q^2 * N + y + q * (1) * D
    (4 * y ≤ D ∧ D ≤ 5 * y ∧ N ≤ 2 * D - 3 * y → R ^ 32 * (1000 * N - 264 * y - 25 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (5 * y ≤ D ∧ D ≤ 7 * y ∧ N ≤ 3 * D - 8 * y → R ^ 32 * (1110 * N - 490 * y - 45 * D) ≤ M_init * R ^ 9 * nv_old) ∧
    (7 * y ≤ D → R ^ 32 * (638 * N - 5417 * y + 1424 * D) ≤ M_init * R ^ 9 * nv_old) := by
  intro nv_old
  have hNp : (0 : ℚ) < N := by linarith
  have hDp : (0 : ℚ) ≤ D := hD
  have hRc : R ^ 32 = 1385457655917720446155078578594328834307024159828992263030782352249084475361048362409627064949648782198304197612039452161 / 23283064365386962890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold R; norm_num
  have hMR9 : M_init * R ^ 9 = 536219194728928621045534593798060327 / 195312500000000000000000000000000 := by unfold M_init R; norm_num
  have hmono : (6^2 * N + y + 6 * (1) * D) ≤ nv_old := by
    dsimp only [nv_old]
    have h1 : 0 ≤ (q - 6) * ((q + 6) * N + (1) * D) := by
      apply mul_nonneg (by linarith); nlinarith
    linarith
  refine ⟨fun ⟨h4, h5, hnb1⟩ => ?_, fun ⟨h5, h7, hnb2⟩ => ?_, fun h7 => ?_⟩
  · rw [hMR9, hRc]; linarith
  · rw [hMR9, hRc]; have hcs5 := cs_bound_5 hNp hDp h5 hcs; linarith
  · rw [hMR9, hRc]; have hcs7 := cs_bound_7 hNp hDp h7 hcs; linarith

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
    c0 + crest ≤ 197 := by
  set v' := v.subMul (sgn * q) u
  have hcomm : v'.dot u = u.dot v' := Vec2.dot_comm v' u
  have hc0_le32 : c0 ≤ 32 := by
    rcases hcond with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ |
      ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  rcases hrest with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ | ⟨hle12, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _⟩ | ⟨hphi_r, hnb_r⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · -- Nonterminal continuation: prove R^(c0 + crest) * baseR <= M_init * R^9 * v.norm < R^197 * baseR
    have hsq : sgn^2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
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
    have hnb_q : (4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) ∨
                 (5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) ∨
                 (7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ)) := by
      rcases hnb_r with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h1
      · rw [hcomm] at h1 h2 h3; exact Or.inl ⟨by exact_mod_cast le_of_lt h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩
      · rw [hcomm] at h1 h2 h3; exact Or.inr (Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast le_of_lt h2, by exact_mod_cast le_of_lt h3⟩)
      · rw [hcomm] at h1; exact Or.inr (Or.inr (by exact_mod_cast h1))
    have hphi_split : ∀ (target : ℚ),
        ((4 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 5 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 2 * ((|2 * u.dot v'| : Int) : ℚ) - 3 * (v'.norm : ℚ)) → R ^ c0 * (1000 * (u.norm : ℚ) - 264 * (v'.norm : ℚ) - 25 * ((|2 * u.dot v'| : Int) : ℚ)) ≤ target) →
        ((5 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) ∧ ((|2 * u.dot v'| : Int) : ℚ) ≤ 7 * (v'.norm : ℚ) ∧ (u.norm : ℚ) ≤ 3 * ((|2 * u.dot v'| : Int) : ℚ) - 8 * (v'.norm : ℚ)) → R ^ c0 * (1110 * (u.norm : ℚ) - 490 * (v'.norm : ℚ) - 45 * ((|2 * u.dot v'| : Int) : ℚ)) ≤ target) →
        (7 * (v'.norm : ℚ) ≤ ((|2 * u.dot v'| : Int) : ℚ) → R ^ c0 * (638 * (u.norm : ℚ) - 5417 * (v'.norm : ℚ) + 1424 * ((|2 * u.dot v'| : Int) : ℚ)) ≤ target) →
        R ^ c0 * phiB v' u ≤ target := by
      intro target h1 h2 h3
      rcases hnb_r with ⟨a, b, d⟩ | ⟨a, b, d⟩ | a
      · unfold phiB; rw [if_pos b]; unfold phi1; rw [hcomm]; exact h1 ⟨by rw [hcomm] at a; exact_mod_cast le_of_lt a, by rw [hcomm] at b; exact_mod_cast le_of_lt b, by rw [hcomm] at d; exact_mod_cast le_of_lt d⟩
      · unfold phiB; rw [if_neg (by omega), if_pos b]; unfold phi2; rw [hcomm]; exact h2 ⟨by rw [hcomm] at a; exact_mod_cast a, by rw [hcomm] at b; exact_mod_cast le_of_lt b, by rw [hcomm] at d; exact_mod_cast le_of_lt d⟩
      · unfold phiB; rw [if_neg (by omega), if_neg (by omega)]; unfold phi3; rw [hcomm]; exact h3 (by rw [hcomm] at a; exact_mod_cast a)
    have hr0 : R ^ c0 * phiB v' u ≤ M_init * R ^ 9 * (v.norm : ℚ) := by
      rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩ | ⟨hq6, rfl, rfl⟩
      · rw [hnvq]; have hm := r0_step_1_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_2_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_2_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_3_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_3_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_4_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_4_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_5_neg hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_5_pos hNq hyq hDq hDNq hcs hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_6_neg (q := (q : ℚ)) hNq hyq hDq hDNq hcs (by exact_mod_cast hq6) hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
      · rw [hnvq]; have hm := r0_step_6_pos (q := (q : ℚ)) hNq hyq hDq hDNq hcs (by exact_mod_cast hq6) hnb_q
        exact hphi_split _ (fun h => by have := hm.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.1 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith) (fun h => by have := hm.2.2 h; simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at this ⊢; linarith)
    have htot : R ^ (c0 + crest) * baseR ≤ M_init * R ^ 9 * (2 * 131071^2 : ℚ) := by
      have h1 : R ^ (c0 + crest) * baseR ≤ R ^ c0 * phiB v' u := by
        rw [pow_add, mul_assoc]; exact mul_le_mul_of_nonneg_left hphi_r (pow_nonneg (le_of_lt R_pos) c0)
      have h2 : (v.norm : ℚ) ≤ (2 * 131071^2 : ℚ) := by exact_mod_cast hnv_max
      have hMR_nn : (0 : ℚ) ≤ M_init * R ^ 9 := by unfold M_init R; positivity
      exact le_trans (le_trans h1 hr0) (mul_le_mul_of_nonneg_left h2 hMR_nn)
    have hstrict : M_init * R ^ 9 * (2 * 131071^2 : ℚ) < R ^ 198 * baseR := by
      have h1 : M_init * (2 * 131071^2 : ℚ) < R ^ 189 * baseR := by unfold M_init R baseR; norm_num
      have hR9 : (0 : ℚ) < R ^ 9 := pow_pos R_pos 9
      have hmul := mul_lt_mul_of_pos_right h1 hR9
      have hpow : R ^ 189 * baseR * R ^ 9 = R ^ 198 * baseR := by rw [show (198 : Nat) = 189 + 9 by decide, pow_add]; ring
      linarith
    by_contra hgt
    have h197 : 198 ≤ c0 + crest := by omega
    have hpow_le : R ^ 198 * baseR ≤ R ^ (c0 + crest) * baseR :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ R_ge_one h197) (le_of_lt baseR_pos)
    linarith

end HermiteSVP.Fast244
