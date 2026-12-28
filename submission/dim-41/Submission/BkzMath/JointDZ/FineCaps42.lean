import Submission.BkzMath.JointDZ.Harmonic42
open scoped BigOperators
namespace JointDZ.Dim42
set_option maxHeartbeats 2000000

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (f : ℝ → ℝ) (c : ℝ) (cap : ℕ) (hc : 0 < c)
    (hoff : ∀ i j, i ≠ j → f (∑ a, u i a * u j a) ≤ 0)
    (hlo : c * (N : ℝ)^2 ≤ ∑ i, ∑ j, f (∑ a, u i a * u j a))
    (hval : f 1 ≤ c * cap) : N ≤ cap := by
  classical
  have hup : (∑ i, ∑ j, f (∑ a, u i a * u j a)) ≤ (N : ℝ)*f 1 := by
    calc
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, if i=j then f 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h : i=j
        · subst j
          simp only [if_true]
          have h1 : ∑ a, u i a * u i a = 1 := by simpa only [← pow_two] using hu i
          rw [h1]
        · simp only [h, if_false]
          exact hoff i j h
      _ = _ := by simp [mul_comm]
  have h := hlo.trans (hup.trans (mul_le_mul_of_nonneg_left hval (by positivity)))
  by_cases hN : N = 0
  · simp [hN]
  · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hcN : 0 < c*(N : ℝ) := mul_pos hc hNp
    have h' : c*(N : ℝ)*(N : ℝ) ≤ c*(N : ℝ)*(cap : ℝ) := by nlinarith only [h]
    exact_mod_cast (le_of_mul_le_mul_left h' hcN)

noncomputable def Fcap0 (t : ℝ) : ℝ := (14558875944403415625000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((334389 : ℝ) / 12500000))^2 * (t^2 - ((5396949 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (141714290743720771599565226435885497317 : ℝ) + (2614188065248151428151852992882971855720 : ℝ) * G2 t + (3624913065261051370198870683193767327801 : ℝ) * G4 t + (22497703701605607699519203397392028125000 : ℝ) * G6 t + (3725512545335359425623085409179687500000 : ℝ) * G8 t + (5481260100030436814941406250000000000000 : ℝ) * G10 t + (405511887551879882812500000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 58070359 := by
  apply spherical_bound u hu Fcap0 141714290743720771599565226435885497317 58070359 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (14558875944403415625000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2614188065248151428151852992882971855720 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3624913065261051370198870683193767327801 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (22497703701605607699519203397392028125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3725512545335359425623085409179687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (5481260100030436814941406250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (405511887551879882812500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (699105547796455800000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((1338909 : ℝ) / 50000000))^2 * (t^2 - ((10798213 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (6744174936186239071108490100387292375959 : ℝ) + (125188225060945375518538031257590159463440 : ℝ) * G2 t + (173748715988803682106392354638102063195827 : ℝ) * G4 t + (1078941348257939289836233794428978322500000 : ℝ) * G6 t + (178744602609191036808765895953125000000000 : ℝ) * G8 t + (263089626673894230065625000000000000000000 : ℝ) * G10 t + (19472355652148437500000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 58577410 := by
  apply spherical_bound u hu Fcap1 6744174936186239071108490100387292375959 58577410 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (699105547796455800000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (125188225060945375518538031257590159463440 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (173748715988803682106392354638102063195827 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1078941348257939289836233794428978322500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (178744602609191036808765895953125000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (263089626673894230065625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (19472355652148437500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (43711569134079721875000000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((334861 : ℝ) / 12500000))^2 * (t^2 - ((5401263 : ℝ) / 50000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (417894658014340997391733450992204797871 : ℝ) + (7806290441473180078023259063353001194360 : ℝ) * G2 t + (10844846909073475706403870964016857757163 : ℝ) * G4 t + (67380580678158799536906998325588214375000 : ℝ) * G6 t + (11167437552977506404043911399414062500000 : ℝ) * G8 t + (16443408313020229925097656250000000000000 : ℝ) * G10 t + (1217508891146850585937500000000000000000 : ℝ) * G12 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 59093047 := by
  apply spherical_bound u hu Fcap2 417894658014340997391733450992204797871 59093047 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (43711569134079721875000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (7806290441473180078023259063353001194360 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (10844846909073475706403870964016857757163 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (67380580678158799536906998325588214375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11167437552977506404043911399414062500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (16443408313020229925097656250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1217508891146850585937500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (699664720377823200000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((2679957 : ℝ) / 100000000))^2 * (t^2 - ((10810129 : ℝ) / 100000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (6627987574984408727229389978782464429579 : ℝ) + (124602505086750087434777741174668267000140 : ℝ) * G2 t + (173251390996975128767794547204906044190187 : ℝ) * G4 t + (1076976775626848577099036459543832330000000 : ℝ) * G6 t + (178576097211862445425457309875000000000000 : ℝ) * G8 t + (263067598322459832825000000000000000000000 : ℝ) * G10 t + (19487930421093750000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 59617481 := by
  apply spherical_bound u hu Fcap3 6627987574984408727229389978782464429579 59617481 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (699664720377823200000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (124602505086750087434777741174668267000140 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (173251390996975128767794547204906044190187 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1076976775626848577099036459543832330000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (178576097211862445425457309875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (263067598322459832825000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (19487930421093750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (447964409916223200000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((2681027 : ℝ) / 100000000))^2 * (t^2 - ((10814443 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (4204912233998583775392373830382142011551 : ℝ) + (79561854650496632250857489941919250854160 : ℝ) * G2 t + (110733114375066532887904584855227519614203 : ℝ) * G4 t + (688719966483286498778288655079145450000000 : ℝ) * G6 t + (114246667407316709280720002375000000000000 : ℝ) * G8 t + (168366325288304422125000000000000000000000 : ℝ) * G10 t + (12477260889843750000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 60150945 := by
  apply spherical_bound u hu Fcap4 4204912233998583775392373830382142011551 60150945 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (447964409916223200000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (79561854650496632250857489941919250854160 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (110733114375066532887904584855227519614203 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (688719966483286498778288655079145450000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (114246667407316709280720002375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (168366325288304422125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (12477260889843750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (1750560291235255500000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((335467 : ℝ) / 12500000))^2 * (t^2 - ((2163751 : ℝ) / 20000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (16280410493950053593505813232267494231 : ℝ) + (310059143412271919301448996561325181960 : ℝ) * G2 t + (431934962216502180015308029494145104243 : ℝ) * G4 t + (2687943642836345415171670319489315125000 : ℝ) * G6 t + (446075792256256340193875273476562500000 : ℝ) * G8 t + (657653206878144807257812500000000000000 : ℝ) * G10 t + (48758778540527343750000000000000000000 : ℝ) * G12 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 60693690 := by
  apply spherical_bound u hu Fcap5 16280410493950053593505813232267494231 60693690 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (1750560291235255500000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (310059143412271919301448996561325181960 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (431934962216502180015308029494145104243 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2687943642836345415171670319489315125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (446075792256256340193875273476562500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (657653206878144807257812500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (48758778540527343750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (50906433077270700910596330500254218750000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * (t^2 - ((2301 : ℝ) / 100000000))^2 * (t^2 - ((336011 : ℝ) / 12500000))^2 * (t^2 - ((10826361 : ℝ) / 100000000))^2 * ((t^2 + ((-286910280546529 : ℝ) / 371036725200000))^2 + ((326051461752975222795732063995309 : ℝ) / 1434044285907711615000000000000000))
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (131020034198534256348623184421451913549405251157701100461974999945973001160948745317449 : ℝ) + (1397040838449002706455428234547320693566582862952719093825092228343631779251273602238111 : ℝ) * G2 t + (1835650428496841523770627897126986920530409638653641608985921092272659535185878568750000 : ℝ) * G4 t + (11353552851886163666661769957247921668458540034067707866405091917562530575489257812500000 : ℝ) * G6 t + (1918301387670455472071275697620833220142229300347773106568096752396533203125000000000000 : ℝ) * G8 t + (2951737592205934348642067763126235288100115606924306165473463134765625000000000000000000 : ℝ) * G10 t + (237783695587601834177433313471524931916672161062614135742187500000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (5838097317216925626118480580449104309082031250000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 61112040 := by
  apply spherical_bound u hu Fcap6 131020034198534256348623184421451913549405251157701100461974999945973001160948745317449 61112040 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (50906433077270700910596330500254218750000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1397040838449002706455428234547320693566582862952719093825092228343631779251273602238111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1835650428496841523770627897126986920530409638653641608985921092272659535185878568750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11353552851886163666661769957247921668458540034067707866405091917562530575489257812500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1918301387670455472071275697620833220142229300347773106568096752396533203125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2951737592205934348642067763126235288100115606924306165473463134765625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (237783695587601834177433313471524931916672161062614135742187500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (5838097317216925626118480580449104309082031250000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (1036935747484310485198427040000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * (t^2 - ((7459 : ℝ) / 100000000))^2 * (t^2 - ((2699023 : ℝ) / 100000000))^2 * (t^2 - ((10837267 : ℝ) / 100000000))^2 * ((t^2 + ((-280181785181103 : ℝ) / 362485300000000))^2 + ((59633861024172335584756419 : ℝ) / 262791185432180000000000000))
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (2653243186919285972303912509441184588334121296081872688737351579293719701803260963 : ℝ) + (28310427738926045173579475606529238841213009382551203052798387782847996119704850632 : ℝ) * G2 t + (37215098547601490280833866891100426032708472553001409635918776380542351944000000000 : ℝ) * G4 t + (230272586807451531529584696773288737739268229050510250634703661678100000000000000000 : ℝ) * G6 t + (38924620744115327830837703445397921253131405764894743853350000000000000000000000000 : ℝ) * G8 t + (59925649438711844004255604933396081671462788191459327500000000000000000000000000000 : ℝ) * G10 t + (4830455726015015602751718438220078118946131250000000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (118918797479397970131225585937500000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 61362124 := by
  apply spherical_bound u hu Fcap7 2653243186919285972303912509441184588334121296081872688737351579293719701803260963 61362124 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (1036935747484310485198427040000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (28310427738926045173579475606529238841213009382551203052798387782847996119704850632 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (37215098547601490280833866891100426032708472553001409635918776380542351944000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (230272586807451531529584696773288737739268229050510250634703661678100000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (38924620744115327830837703445397921253131405764894743853350000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (59925649438711844004255604933396081671462788191459327500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4830455726015015602751718438220078118946131250000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (118918797479397970131225585937500000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (2177218543323394879543213388029620000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * (t^2 - ((12531 : ℝ) / 100000000))^2 * (t^2 - ((2709983 : ℝ) / 100000000))^2 * (t^2 - ((10848179 : ℝ) / 100000000))^2 * ((t^2 + ((-71725537870943079 : ℝ) / 92833299700000000))^2 + ((97593038746768351963449803205143 : ℝ) / 430901076659501004500000000000000))
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (5538431172096879210353570970087839388556468459787245241204085042558897776680031061354879 : ℝ) + (59136563330573959400736718205077245289121932520756313800551834198783797070006882692439881 : ℝ) * G2 t + (77771557624712111879619207071865462359316310347701717659708111188629136811453935000000000 : ℝ) * G4 t + (481421072952347735427414381441354470315224523762735160513278183530327754982500000000000000 : ℝ) * G6 t + (81414967082157561560536746084115453941615230377361805317937894918875000000000000000000000 : ℝ) * G8 t + (125406465223398841976708266511128078226853667942123920701955937500000000000000000000000000 : ℝ) * G10 t + (10115005802671690604049149913105028532570895288799218750000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (249689734055370833872038672409057617187500000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 61613561 := by
  apply spherical_bound u hu Fcap8 5538431172096879210353570970087839388556468459787245241204085042558897776680031061354879 61613561 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (2177218543323394879543213388029620000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (59136563330573959400736718205077245289121932520756313800551834198783797070006882692439881 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (77771557624712111879619207071865462359316310347701717659708111188629136811453935000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (481421072952347735427414381441354470315224523762735160513278183530327754982500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (81414967082157561560536746084115453941615230377361805317937894918875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (125406465223398841976708266511128078226853667942123920701955937500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (10115005802671690604049149913105028532570895288799218750000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (249689734055370833872038672409057617187500000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (22706539721048739171958216875000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((17693 : ℝ) / 100000000))^2 * (t^2 - ((679829 : ℝ) / 25000000))^2 * (t^2 - ((10859097 : ℝ) / 100000000))^2 * ((t^2 + ((-358629717761039 : ℝ) / 464351850000000))^2 + ((10399108913040107086721233 : ℝ) / 45999496660996800000000000))
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (57429033350508846557579059100061828995425835067977754595875723180688779077658129 : ℝ) + (613666648207847783007663180232374515546159573157579570592592631964619344604712631 : ℝ) * G2 t + (807414842438798752919588088749934604110034722800829971946067682548549599812500000 : ℝ) * G4 t + (5000145311045406048570608059888886204524078111088086834066021550780957031250000000 : ℝ) * G6 t + (845973771286004611907623877620952988660637692177380078504028320312500000000000000 : ℝ) * G8 t + (1303753717854922208577870922646250004479829766544599321289062500000000000000000000 : ℝ) * G10 t + (105221322442560769188112278315816927850512829589843750000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (2604051798866310181782245635986328125000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 61866362 := by
  apply spherical_bound u hu Fcap9 57429033350508846557579059100061828995425835067977754595875723180688779077658129 61866362 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (22706539721048739171958216875000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (613666648207847783007663180232374515546159573157579570592592631964619344604712631 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (807414842438798752919588088749934604110034722800829971946067682548549599812500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (5000145311045406048570608059888886204524078111088086834066021550780957031250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (845973771286004611907623877620952988660637692177380078504028320312500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1303753717854922208577870922646250004479829766544599321289062500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (105221322442560769188112278315816927850512829589843750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (2604051798866310181782245635986328125000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (34100620132493362899422369335750312500000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * (t^2 - ((22673 : ℝ) / 100000000))^2 * (t^2 - ((682581 : ℝ) / 25000000))^2 * (t^2 - ((5435011 : ℝ) / 50000000))^2 * ((t^2 + ((-71724939722413937 : ℝ) / 92907447700000000))^2 + ((7790442189296841216995667433611 : ℝ) / 34527175352512941160000000000000))
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (85743059519069223646748262645908717226997453193834848318256213193678322812285567678381 : ℝ) + (916858569917287971796177746364172351215921564674654219536249949221402398798744057361259 : ℝ) * G2 t + (1206864568746551428345604750775296928759732712024611582393065166475881614206318687500000 : ℝ) * G4 t + (7476969164072400485729717014152527313054034515804470493592603762987224968457031250000000 : ℝ) * G6 t + (1265600859187948768809383266135820270449874088522434686116496388464355468750000000000000 : ℝ) * G8 t + (1951473389817766878456858510941805852787050730577569975550324707031250000000000000000000 : ℝ) * G10 t + (157594708310995518058380162312803711900869216669885253906250000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (3910757970584110172440469416379928588867187500000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 62120538 := by
  apply spherical_bound u hu Fcap10 85743059519069223646748262645908717226997453193834848318256213193678322812285567678381 62120538 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (34100620132493362899422369335750312500000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (916858569917287971796177746364172351215921564674654219536249949221402398798744057361259 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1206864568746551428345604750775296928759732712024611582393065166475881614206318687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7476969164072400485729717014152527313054034515804470493592603762987224968457031250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1265600859187948768809383266135820270449874088522434686116496388464355468750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1951473389817766878456858510941805852787050730577569975550324707031250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (157594708310995518058380162312803711900869216669885253906250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (3910757970584110172440469416379928588867187500000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (33341280688184136061639856861250000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * (t^2 - ((13803 : ℝ) / 50000000))^2 * (t^2 - ((1370679 : ℝ) / 50000000))^2 * (t^2 - ((10880953 : ℝ) / 100000000))^2 * ((t^2 + ((-4482745801047639 : ℝ) / 5809033300000000))^2 + ((3799585344814099655377601786361 : ℝ) / 16872433940254445000000000000000))
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (83343817579110558375261537163768937272002225389520140387880812329012015844878216887 : ℝ) + (891826420384576715354569530150965100546818406920807500415068951329671412827831221143 : ℝ) * G2 t + (1174433677055859972167123531247112047959627059298427271175630991120838811231550000000 : ℝ) * G4 t + (7279082857504583437440280351288176284490356546352225969095595263340032593750000000000 : ℝ) * G6 t + (1232663901602087393105252947268670140437045323671974724029952436718750000000000000000 : ℝ) * G8 t + (1901681160553525779206089031866902261156865155264705307353515625000000000000000000000 : ℝ) * G10 t + (153669428205243199559774925258390459434875941723632812500000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (3823674721872700660819544792175292968750000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 62376103 := by
  apply spherical_bound u hu Fcap11 83343817579110558375261537163768937272002225389520140387880812329012015844878216887 62376103 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (33341280688184136061639856861250000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (891826420384576715354569530150965100546818406920807500415068951329671412827831221143 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1174433677055859972167123531247112047959627059298427271175630991120838811231550000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7279082857504583437440280351288176284490356546352225969095595263340032593750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1232663901602087393105252947268670140437045323671974724029952436718750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1901681160553525779206089031866902261156865155264705307353515625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (153669428205243199559774925258390459434875941723632812500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (3823674721872700660819544792175292968750000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (87506850536258314254245134197415200000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * (t^2 - ((32479 : ℝ) / 100000000))^2 * (t^2 - ((550151 : ℝ) / 20000000))^2 * (t^2 - ((10888581 : ℝ) / 100000000))^2 * ((t^2 + ((-14345511595998161 : ℝ) / 18596325060000000))^2 + ((161979921830502669364165526817439 : ℝ) / 720465220285800007500000000000000))
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (217522983035756658433476395639112680628992051357369577118698542278500098756136899014527 : ℝ) + (2329780088409232035889772611384047100349469491858023130113533777568434075740180022841353 : ℝ) * G2 t + (3069709933323982915180873729836317022349813520268489484909328590194945018794492040000000 : ℝ) * G4 t + (19034309133038296787783296488996418644327188199399482040718793153529111245140000000000000 : ℝ) * G6 t + (3224704026302672397346578214781103184131408749484593402797096901725000000000000000000000 : ℝ) * G8 t + (4977144286315875573587499510294801713456835785224161269479237500000000000000000000000000 : ℝ) * G10 t + (402398732844483506587834925058506810536259813988656250000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (10035539291829364648538642770385742187500000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 62633064 := by
  apply spherical_bound u hu Fcap12 217522983035756658433476395639112680628992051357369577118698542278500098756136899014527 62633064 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (87506850536258314254245134197415200000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2329780088409232035889772611384047100349469491858023130113533777568434075740180022841353 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3069709933323982915180873729836317022349813520268489484909328590194945018794492040000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (19034309133038296787783296488996418644327188199399482040718793153529111245140000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3224704026302672397346578214781103184131408749484593402797096901725000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4977144286315875573587499510294801713456835785224161269479237500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (402398732844483506587834925058506810536259813988656250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (10035539291829364648538642770385742187500000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (339516828999207388152096331787500000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * (t^2 - ((3717 : ℝ) / 10000000))^2 * (t^2 - ((690459 : ℝ) / 25000000))^2 * (t^2 - ((10899523 : ℝ) / 100000000))^2 * ((t^2 + ((-17931672513261923 : ℝ) / 23254681300000000))^2 + ((60673620989653150737209264017927 : ℝ) / 270390101182284845000000000000000))
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (839033389032712327720287496646793785543910406548436181830445371583774834517629219 : ℝ) + (8992870113087704094613266249717071643732915041624406351988035141409774520015155141 : ℝ) * G2 t + (11854226021381837682156296392969002125862253791785678077463537066315570148907500000 : ℝ) * G4 t + (73535002770406133285572898814913763242030352948042805572006018041061310468750000000 : ℝ) * G6 t + (12463599611085748931036709942111689281743329826125755627507403683593750000000000000 : ℝ) * G8 t + (19246891944181718772842338455236609498456540246593839293261718750000000000000000000 : ℝ) * G10 t + (1557066411972785465392817965615185646120989472753906250000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (38936774170007128908279466629028320312500000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 62891433 := by
  apply spherical_bound u hu Fcap13 839033389032712327720287496646793785543910406548436181830445371583774834517629219 62891433 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (339516828999207388152096331787500000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8992870113087704094613266249717071643732915041624406351988035141409774520015155141 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (11854226021381837682156296392969002125862253791785678077463537066315570148907500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (73535002770406133285572898814913763242030352948042805572006018041061310468750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (12463599611085748931036709942111689281743329826125755627507403683593750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (19246891944181718772842338455236609498456540246593839293261718750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1557066411972785465392817965615185646120989472753906250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (38936774170007128908279466629028320312500000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (137057080297813355513124091582031250000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((2623 : ℝ) / 6250000))^2 * (t^2 - ((1385637 : ℝ) / 50000000))^2 * (t^2 - ((10910471 : ℝ) / 100000000))^2 * ((t^2 + ((-2869089159717571 : ℝ) / 3722233300000000))^2 + ((310327434742874738416070081159 : ℝ) / 1385502073962889000000000000000))
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (336752129853557284372551826782941389367695970596413970584142711061671060721309709 : ℝ) + (3612191407733471814904698875113964656223717842958746652504292505901126551186084251 : ℝ) * G2 t + (4763714814719689227818606164128248097315052478074111243225904736208737264046875000 : ℝ) * G4 t + (29562978519141760205521404394894957781727054753287366514242992062056373291015625000 : ℝ) * G6 t + (5012937962140424704296094775189565891243952719338724663953964813232421875000000000 : ℝ) * G8 t + (7745187026943665859222610877526109204189545287081515081329345703125000000000000000 : ℝ) * G10 t + (626959875779744163743133162622082255369911450195312500000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (15718103281322029520564004778861999511718750000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 63151224 := by
  apply spherical_bound u hu Fcap14 336752129853557284372551826782941389367695970596413970584142711061671060721309709 63151224 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (137057080297813355513124091582031250000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3612191407733471814904698875113964656223717842958746652504292505901126551186084251 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4763714814719689227818606164128248097315052478074111243225904736208737264046875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (29562978519141760205521404394894957781727054753287366514242992062056373291015625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5012937962140424704296094775189565891243952719338724663953964813232421875000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (7745187026943665859222610877526109204189545287081515081329345703125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (626959875779744163743133162622082255369911450195312500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (15718103281322029520564004778861999511718750000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (314074261388994884292902136750000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * (t^2 - ((11657 : ℝ) / 25000000))^2 * (t^2 - ((695601 : ℝ) / 25000000))^2 * (t^2 - ((436857 : ℝ) / 4000000))^2 * ((t^2 + ((-1120723436331739 : ℝ) / 1454577300000000))^2 + ((78830338356208003399197139691 : ℝ) / 352632520279215000000000000000))
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (767168737154187804921315903737992356961811485466810617307053330298527972555473 : ℝ) + (8234969236994955487261944804148369390294593197190662672102729888357520103440522 : ℝ) * G2 t + (10864988968914411596533863007576578353003179106333208758811147953518512006000000 : ℝ) * G4 t + (67454784502951971967789191504217551106706394212056654145978825202543725000000000 : ℝ) * G6 t + (11443357895831491670392215999931171529878306526894744464398502812500000000000000 : ℝ) * G8 t + (17689673709809803850329300598203258037924182683675885990234375000000000000000000 : ℝ) * G10 t + (1432840965299971487480590570641120929079376895507812500000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (36018946761380221254223823547363281250000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 63412451 := by
  apply spherical_bound u hu Fcap15 767168737154187804921315903737992356961811485466810617307053330298527972555473 63412451 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (314074261388994884292902136750000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8234969236994955487261944804148369390294593197190662672102729888357520103440522 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (10864988968914411596533863007576578353003179106333208758811147953518512006000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (67454784502951971967789191504217551106706394212056654145978825202543725000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11443357895831491670392215999931171529878306526894744464398502812500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (17689673709809803850329300598203258037924182683675885990234375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1432840965299971487480590570641120929079376895507812500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (36018946761380221254223823547363281250000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (3219969388529541346123435056794794921875000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * (t^2 - ((12827 : ℝ) / 25000000))^2 * (t^2 - ((1395941 : ℝ) / 50000000))^2 * (t^2 - ((5466193 : ℝ) / 50000000))^2 * ((t^2 + ((-8965858412465729 : ℝ) / 11641258662500000))^2 + ((48383221544723208009651022269811 : ℝ) / 216830245195570062250000000000000))
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (7819850273561882092025737849883814865106149964446809718443251596542889805675230019991 : ℝ) + (84006775804110885131237484759183518875706723828444263411072558330945028939372843228049 : ℝ) * G2 t + (110887323093991550506796158625279975856688288042424736795120238238205385063185562500000 : ℝ) * G4 t + (688726570373429086347246117928323885757522802056572603552537153626006811113281250000000 : ℝ) * G6 t + (116891303693698595026468923380754108271542002015849099901874908609863281250000000000000 : ℝ) * G8 t + (180788521446951320031976988252356481377078099594663215354957275390625000000000000000000 : ℝ) * G10 t + (14652447556944059896184599958381075106818199547169494628906250000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (369275423798810829227443387694656848907470703125000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 63675125 := by
  apply spherical_bound u hu Fcap16 7819850273561882092025737849883814865106149964446809718443251596542889805675230019991 63675125 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (3219969388529541346123435056794794921875000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (84006775804110885131237484759183518875706723828444263411072558330945028939372843228049 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (110887323093991550506796158625279975856688288042424736795120238238205385063185562500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (688726570373429086347246117928323885757522802056572603552537153626006811113281250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (116891303693698595026468923380754108271542002015849099901874908609863281250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (180788521446951320031976988252356481377078099594663215354957275390625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (14652447556944059896184599958381075106818199547169494628906250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (369275423798810829227443387694656848907470703125000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (214921478550509394461739877060125000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * (t^2 - ((2787 : ℝ) / 5000000))^2 * (t^2 - ((140153 : ℝ) / 5000000))^2 * (t^2 - ((10943353 : ℝ) / 100000000))^2 * ((t^2 + ((-17931515143952459 : ℝ) / 23291799700000000))^2 + ((60410444885629877746566792459481 : ℝ) / 271253966632460045000000000000000))
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (518890825613034491565899869341080648953098139806876170855280636732701214027787497 : ℝ) + (5578380092552588395849259157102347722349853197040934803413451283942657874087865183 : ℝ) * G2 t + (7366622094691934479788456165893951464842678385764374419662927791649725694750000000 : ℝ) * G4 t + (45773522500135356234690180252342765538418357675491373941138584826092884687500000000 : ℝ) * G6 t + (7772237569088787325612585621361719059635467736101029459261913445312500000000000000 : ℝ) * G8 t + (12027105398990935410460084204220422663880405201651013790227539062500000000000000000 : ℝ) * G10 t + (975371939089906743130031986280929033980127640860839843750000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (24647818192908344872803824901580810546875000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 63939259 := by
  apply spherical_bound u hu Fcap17 518890825613034491565899869341080648953098139806876170855280636732701214027787497 63939259 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (214921478550509394461739877060125000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5578380092552588395849259157102347722349853197040934803413451283942657874087865183 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (7366622094691934479788456165893951464842678385764374419662927791649725694750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (45773522500135356234690180252342765538418357675491373941138584826092884687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7772237569088787325612585621361719059635467736101029459261913445312500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12027105398990935410460084204220422663880405201651013790227539062500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (975371939089906743130031986280929033980127640860839843750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (24647818192908344872803824901580810546875000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (150233777285509828568729919831165000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * (t^2 - ((60357 : ℝ) / 100000000))^2 * (t^2 - ((140629 : ℝ) / 5000000))^2 * (t^2 - ((10954327 : ℝ) / 100000000))^2 * ((t^2 + ((-280182044602792 : ℝ) / 364079436328125))^2 + ((321854166130605598784840726264471 : ℝ) / 1447841365546382415000000000000000))
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (360618133007318213977222082630804043808879209891597829375111357227017763283894278459 : ℝ) + (3879956394651901111858308029765305735569428250952746599192038588211801612337907251501 : ℝ) * G2 t + (5126103820413255404067756752131002737089755111254668157896135416569197579164037500000 : ℝ) * G4 t + (31865059669608816408379860950371227532289199659167384371145421434944995456093750000000 : ℝ) * G6 t + (5413037492003834150982225507538251481196572241382129715350903100071875000000000000000 : ℝ) * G8 t + (8380662604206338972231380788894594833115520845462085433020898437500000000000000000000 : ℝ) * G10 t + (680062311923271239378486020034834591764417590510351562500000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (17229245089605555060433410472869873046875000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 64204866 := by
  apply spherical_bound u hu Fcap18 360618133007318213977222082630804043808879209891597829375111357227017763283894278459 64204866 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (150233777285509828568729919831165000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3879956394651901111858308029765305735569428250952746599192038588211801612337907251501 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5126103820413255404067756752131002737089755111254668157896135416569197579164037500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (31865059669608816408379860950371227532289199659167384371145421434944995456093750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5413037492003834150982225507538251481196572241382129715350903100071875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (8380662604206338972231380788894594833115520845462085433020898437500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (680062311923271239378486020034834591764417590510351562500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (17229245089605555060433410472869873046875000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (1402577813986260234924675292968750000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * (t^2 - ((8081 : ℝ) / 12500000))^2 * (t^2 - ((1411903 : ℝ) / 50000000))^2 * (t^2 - ((5480991 : ℝ) / 50000000))^2 * ((t^2 + ((-44830586554467 : ℝ) / 58275925000000))^2 + ((301455874937890153032987431 : ℝ) / 1358433373842250000000000000))
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (3347583275627058488561373135392734987522221554389202453699512548040205353179 : ℝ) + (36049184877364107276173005554639773035137860027621246318194437265317015415331 : ℝ) * G2 t + (47652266455667172796673556612190940244348843498672528639922702101169406250000 : ℝ) * G4 t + (296348154086207688379250519471023689794182965778192728254697673579101562500000 : ℝ) * G6 t + (50363369556633379963423363532664189871022603169069504086059570312500000000000 : ℝ) * G8 t + (78010498940796339418317278881182700570405804133612365722656250000000000000000 : ℝ) * G10 t + (6333707862784180818369086727402753674604415893554687500000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (160851689620289114015176892280578613281250000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 64471953 := by
  apply spherical_bound u hu Fcap19 3347583275627058488561373135392734987522221554389202453699512548040205353179 64471953 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (1402577813986260234924675292968750000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (36049184877364107276173005554639773035137860027621246318194437265317015415331 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (47652266455667172796673556612190940244348843498672528639922702101169406250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (296348154086207688379250519471023689794182965778192728254697673579101562500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (50363369556633379963423363532664189871022603169069504086059570312500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (78010498940796339418317278881182700570405804133612365722656250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6333707862784180818369086727402753674604415893554687500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (160851689620289114015176892280578613281250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (49021266742272370578590785482670898437500000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * (t^2 - ((2159 : ℝ) / 3125000))^2 * (t^2 - ((2833367 : ℝ) / 100000000))^2 * (t^2 - ((5486483 : ℝ) / 50000000))^2 * ((t^2 + ((-71729568123585543 : ℝ) / 93278631700000000))^2 + ((192732044713698279186663226913387 : ℝ) / 870090313182424489000000000000000))
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (116324545128445198668027750603263126415878953540971235025019720990207128869182154059 : ℝ) + (1253682395997293315011747050718864497629515131383158020811414772861635880201352678651 : ℝ) * G2 t + (1657968596766296755440682846789095809300652672750897892532107032791567651730492187500 : ℝ) * G4 t + (10315169634668894175421634503079919499531039649408945119285775377058913222351074218750 : ℝ) * G6 t + (1753813238729954022248632170834434948996704318971104475148543795616149902343750000000 : ℝ) * G8 t + (2717963486392793179501208093075788240507584351102193425203819274902343750000000000000 : ℝ) * G10 t + (220805259071071927844911647167088190209109709096717834472656250000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (5621900977038155417284579519182443618774414062500000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 64740536 := by
  apply spherical_bound u hu Fcap20 116324545128445198668027750603263126415878953540971235025019720990207128869182154059 64740536 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (49021266742272370578590785482670898437500000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1253682395997293315011747050718864497629515131383158020811414772861635880201352678651 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1657968596766296755440682846789095809300652672750897892532107032791567651730492187500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (10315169634668894175421634503079919499531039649408945119285775377058913222351074218750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1753813238729954022248632170834434948996704318971104475148543795616149902343750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2717963486392793179501208093075788240507584351102193425203819274902343750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (220805259071071927844911647167088190209109709096717834472656250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (5621900977038155417284579519182443618774414062500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (359919086292392911231835054041875000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * (t^2 - ((18351 : ℝ) / 25000000))^2 * (t^2 - ((2842947 : ℝ) / 100000000))^2 * (t^2 - ((10983957 : ℝ) / 100000000))^2 * ((t^2 + ((-4483142097885271 : ℝ) / 5832236925000000))^2 + ((20055563072990490426577346200067 : ℝ) / 90706633464889215000000000000000))
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (849130167222883124422171984104484076315001681712163161954889831787674854559136901113 : ℝ) + (9158952256531741054141189077044783511829946619703154073826684038587714023204218624607 : ℝ) * G2 t + (12118127207711029375766867711930903386834651761671744143559244671842662468397987500000 : ℝ) * G4 t + (75425289743032346253180091207140681597780002006272446822732752969256744457031250000000 : ℝ) * G6 t + (12829752133243667517350527006250445772010764876258303073309475077343750000000000000000 : ℝ) * G8 t + (19893002946949379242049066015946282910425199982248939655024414062500000000000000000000 : ℝ) * G10 t + (1617062019248631410173837676376177917536632860937500000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (41276564180195402029709122180938720703125000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 65010632 := by
  apply spherical_bound u hu Fcap21 849130167222883124422171984104484076315001681712163161954889831787674854559136901113 65010632 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (359919086292392911231835054041875000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (9158952256531741054141189077044783511829946619703154073826684038587714023204218624607 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (12118127207711029375766867711930903386834651761671744143559244671842662468397987500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (75425289743032346253180091207140681597780002006272446822732752969256744457031250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (12829752133243667517350527006250445772010764876258303073309475077343750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (19893002946949379242049066015946282910425199982248939655024414062500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1617062019248631410173837676376177917536632860937500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (41276564180195402029709122180938720703125000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (34593533881782589517623345165952812500000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * (t^2 - ((77573 : ℝ) / 100000000))^2 * (t^2 - ((713561 : ℝ) / 25000000))^2 * (t^2 - ((5497477 : ℝ) / 50000000))^2 * ((t^2 + ((-71729492190101217 : ℝ) / 93352957300000000))^2 + ((961571335564802076990487897936419 : ℝ) / 4357387318327811645000000000000000))
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (81134416812116795449840363381396069648091277681435612101321035898433785132093438530653 : ℝ) + (875791912949361380396911422895600401936259357790546618319296575112128014937498479452667 : ℝ) * G2 t + (1159267166118243648336382091553619843514880783621923923888886505978260075475460087500000 : ℝ) * G4 t + (7218482166427094850678835548632311831255699052443330602684154656817655452613281250000000 : ℝ) * G6 t + (1228409820906597387772016701229998219730048230116735548979356583125878906250000000000000 : ℝ) * G8 t + (1905686464706844569613439471710330531333329588705537634159016113281250000000000000000000 : ℝ) * G10 t + (155005598908057403365672292043769736601964802667773437500000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (3967286748253069062730648545026779174804687500000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 65282253 := by
  apply spherical_bound u hu Fcap22 81134416812116795449840363381396069648091277681435612101321035898433785132093438530653 65282253 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (34593533881782589517623345165952812500000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (875791912949361380396911422895600401936259357790546618319296575112128014937498479452667 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1159267166118243648336382091553619843514880783621923923888886505978260075475460087500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7218482166427094850678835548632311831255699052443330602684154656817655452613281250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1228409820906597387772016701229998219730048230116735548979356583125878906250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1905686464706844569613439471710330531333329588705537634159016113281250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (155005598908057403365672292043769736601964802667773437500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (3967286748253069062730648545026779174804687500000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (2642431382175007693901030400000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * (t^2 - ((81859 : ℝ) / 100000000))^2 * (t^2 - ((572773 : ℝ) / 20000000))^2 * (t^2 - ((11005957 : ℝ) / 100000000))^2 * ((t^2 + ((-70048969149897 : ℝ) / 91201300000000))^2 + ((458037484980387604885867001 : ℝ) / 2079419280422500000000000000))
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (6161565891951043340234602239518611931704136890216033236803732183350493650105779 : ℝ) + (66564738764791585703326109324633224651084789343719536515972626855854829864781856 : ℝ) * G2 t + (88151089558013290068318526037658106456760329016527735506550906050776818560000000 : ℝ) * G4 t + (549125182406258049237662768924059598594731253948862540387624021685120000000000000 : ℝ) * G6 t + (93489537281995033694864874854335814901280079150389441490488000000000000000000000 : ℝ) * G8 t + (145108550856638470397076217179840168399484808295058800000000000000000000000000000 : ℝ) * G10 t + (11809992993994767517571751831424241345106900000000000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (303041691013579388964843750000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 65555410 := by
  apply spherical_bound u hu Fcap23 6161565891951043340234602239518611931704136890216033236803732183350493650105779 65555410 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (2642431382175007693901030400000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (66564738764791585703326109324633224651084789343719536515972626855854829864781856 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (88151089558013290068318526037658106456760329016527735506550906050776818560000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (549125182406258049237662768924059598594731253948862540387624021685120000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (93489537281995033694864874854335814901280079150389441490488000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (145108550856638470397076217179840168399484808295058800000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (11809992993994767517571751831424241345106900000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (303041691013579388964843750000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (3408815113059060814917307500000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * (t^2 - ((85967 : ℝ) / 100000000))^2 * (t^2 - ((1436753 : ℝ) / 50000000))^2 * (t^2 - ((11013631 : ℝ) / 100000000))^2 * ((t^2 + ((-7173403883497 : ℝ) / 9342731250000))^2 + ((819010183581702265882105673 : ℝ) / 3724229427615000000000000000))
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (7904002409801045740291835126663788024011753842762272727052015962170413040786683 : ℝ) + (85472641006739781166880760186783202271944221075712111227522513225695683088318637 : ℝ) * G2 t + (113252271164155042476556438155656400019152725407128870443659764985869837975000000 : ℝ) * G4 t + (705801459072899092496255374584533114227395884886817470671925661145640625000000000 : ℝ) * G6 t + (120214937337532644642880368446748921343613269629353228468919531250000000000000000 : ℝ) * G8 t + (186674358804147897298485908543353310168488356250626972656250000000000000000000000 : ℝ) * G10 t + (15200797157088236322717713701814066866048681640625000000000000000000000000000000 : ℝ) * G12 t + (0 : ℝ) * G14 t + (0 : ℝ) * G16 t + (390932798929969471178054809570312500000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 42 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 65830116 := by
  apply spherical_bound u hu Fcap24 7904002409801045740291835126663788024011753842762272727052015962170413040786683 65830116 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (3408815113059060814917307500000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (85472641006739781166880760186783202271944221075712111227522513225695683088318637 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (113252271164155042476556438155656400019152725407128870443659764985869837975000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (705801459072899092496255374584533114227395884886817470671925661145640625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (120214937337532644642880368446748921343613269629353228468919531250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (186674358804147897298485908543353310168488356250626972656250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (15200797157088236322717713701814066866048681640625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (0 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (390932798929969471178054809570312500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap24]

end JointDZ.Dim42
