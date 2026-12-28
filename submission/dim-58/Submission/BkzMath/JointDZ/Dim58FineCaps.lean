import Submission.BkzMath.JointDZ.Dim58Harmonic
open scoped BigOperators
namespace JointDZ.Dim58
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (677432451320556484410000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((1390499 : ℝ) / 100000000))^2 * (t^2 - ((2844753 : ℝ) / 50000000))^2 * (t^2 - ((13262487 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (29512867385893443018160962536806502760294551607214211023329 : ℝ) + (432742824688511152137110001046388402489324315700533905755160 : ℝ) * G2 t + (2286618312980987502708812096909386423367942467985032116606831 : ℝ) * G4 t + (1331628136852781277215964087347602963513993023180686234375000 : ℝ) * G6 t + (2417450671722074042450363209274169971379960482402343750000000 : ℝ) * G8 t + (14207655958280499932077635326815842687968750000000000000000000 : ℝ) * G10 t + (967129408477484611756244255912109375000000000000000000000000 : ℝ) * G12 t + (423699519401740749335136718750000000000000000000000000000000 : ℝ) * G14 t + (16680475425863342285156250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 11200294519 := by
  apply spherical_bound u hu Fcap0 29512867385893443018160962536806502760294551607214211023329 11200294519 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (677432451320556484410000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (432742824688511152137110001046388402489324315700533905755160 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2286618312980987502708812096909386423367942467985032116606831 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1331628136852781277215964087347602963513993023180686234375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2417450671722074042450363209274169971379960482402343750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (14207655958280499932077635326815842687968750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (967129408477484611756244255912109375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (423699519401740749335136718750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (16680475425863342285156250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (271081358881515095056000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((696019 : ℝ) / 50000000))^2 * (t^2 - ((5695759 : ℝ) / 100000000))^2 * (t^2 - ((530833 : ℝ) / 4000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (11741780793914367520252193938523978823270244065118097401 : ℝ) + (172550392196096938838064020849212363889155000433903664040 : ℝ) * G2 t + (912367974487589901812121331284441609128756772442438691639 : ℝ) * G4 t + (531577113534369458754595567066895212957681316558480625000 : ℝ) * G6 t + (965448982785309252971363318042972927245106913343750000000 : ℝ) * G8 t + (5676541554489430103303350693607266795500000000000000000000 : ℝ) * G10 t + (386587438277263815917764141759375000000000000000000000000 : ℝ) * G12 t + (169450564434045592110359375000000000000000000000000000000 : ℝ) * G14 t + (6674858779525878906250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 11259730337 := by
  apply spherical_bound u hu Fcap1 11741780793914367520252193938523978823270244065118097401 11259730337 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (271081358881515095056000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (172550392196096938838064020849212363889155000433903664040 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (912367974487589901812121331284441609128756772442438691639 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (531577113534369458754595567066895212957681316558480625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (965448982785309252971363318042972927245106913343750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (5676541554489430103303350693607266795500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (386587438277263815917764141759375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (169450564434045592110359375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (6674858779525878906250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (173561445698545602480640000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((1394563 : ℝ) / 100000000))^2 * (t^2 - ((228001 : ℝ) / 4000000))^2 * (t^2 - ((2655833 : ℝ) / 20000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (7474427834458292042160373655759132510553327919398028681 : ℝ) + (110088145848046524407612756484551612035693258204434230240 : ℝ) * G2 t + (582498000283927179011338312021841310879727766023104951559 : ℝ) * G4 t + (339547393041183704512406965954098143033446041772613750000 : ℝ) * G6 t + (616950611005739241491542134334443067122528474625000000000 : ℝ) * G8 t + (3629038056848980914959936899896523451800000000000000000000 : ℝ) * G10 t + (247258790394591087252426261709250000000000000000000000000 : ℝ) * G12 t + (108432544768043446430301250000000000000000000000000000000 : ℝ) * G14 t + (4273617870251640625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 11319693039 := by
  apply spherical_bound u hu Fcap2 7474427834458292042160373655759132510553327919398028681 11319693039 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (173561445698545602480640000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (110088145848046524407612756484551612035693258204434230240 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (582498000283927179011338312021841310879727766023104951559 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (339547393041183704512406965954098143033446041772613750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (616950611005739241491542134334443067122528474625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3629038056848980914959936899896523451800000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (247258790394591087252426261709250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (108432544768043446430301250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4273617870251640625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (105975851795160086025000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((279221 : ℝ) / 20000000))^2 * (t^2 - ((1426571 : ℝ) / 25000000))^2 * (t^2 - ((6643753 : ℝ) / 50000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (4537368741204749697545817433238770088657296162018920821 : ℝ) + (66979890301173083930095634260975898570986491377623510840 : ℝ) * G2 t + (354641506499905537283226002033199489415873768022471777519 : ℝ) * G4 t + (206824850518045426671488324959255095377181150303560937500 : ℝ) * G6 t + (375959641593159590823963301035742281393597235742187500000 : ℝ) * G8 t + (2212443222989504008014404350600105322265625000000000000000 : ℝ) * G10 t + (150811429250655671207674739333496093750000000000000000000 : ℝ) * G12 t + (66170482669549310760925292968750000000000000000000000000 : ℝ) * G14 t + (2609452186942291259765625000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 11380189922 := by
  apply spherical_bound u hu Fcap3 4537368741204749697545817433238770088657296162018920821 11380189922 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (105975851795160086025000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (66979890301173083930095634260975898570986491377623510840 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (354641506499905537283226002033199489415873768022471777519 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (206824850518045426671488324959255095377181150303560937500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (375959641593159590823963301035742281393597235742187500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2212443222989504008014404350600105322265625000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (150811429250655671207674739333496093750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (66170482669549310760925292968750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2609452186942291259765625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (106018212482973454726562500000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((87353 : ℝ) / 6250000))^2 * (t^2 - ((2855277 : ℝ) / 50000000))^2 * (t^2 - ((13295849 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (4512945243154437619260899401520562834372719531893450339 : ℝ) + (66773529585149393245105122088076340685553576032773998685 : ℝ) * G2 t + (353798650353209052004325594086353168552609468989601251471 : ℝ) * G4 t + (206433266592072972595985627046382283053483643335146484375 : ℝ) * G6 t + (375408883467745998875094724259800983502065108337402343750 : ℝ) * G8 t + (2210142101294187548657884954684450707397460937500000000000 : ℝ) * G10 t + (150721509750560012545617917507171630859375000000000000000 : ℝ) * G12 t + (66162535856678576745662689208984375000000000000000000000 : ℝ) * G14 t + (2610495237671136856079101562500000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 11441229376 := by
  apply spherical_bound u hu Fcap4 4512945243154437619260899401520562834372719531893450339 11441229376 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (106018212482973454726562500000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (66773529585149393245105122088076340685553576032773998685 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (353798650353209052004325594086353168552609468989601251471 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (206433266592072972595985627046382283053483643335146484375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (375408883467745998875094724259800983502065108337402343750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2210142101294187548657884954684450707397460937500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (150721509750560012545617917507171630859375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (66162535856678576745662689208984375000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2610495237671136856079101562500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (6628786352206644909765625000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((174899 : ℝ) / 12500000))^2 * (t^2 - ((285841 : ℝ) / 5000000))^2 * (t^2 - ((6652097 : ℝ) / 50000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (280523504036624598154970418314127422907477975034155289 : ℝ) + (4160119686008631642184556804724969997921102562369844810 : ℝ) * G2 t + (22057176176107961689444399294825114436715482606878658271 : ℝ) * G4 t + (12875996600739251257518612600222108187772321164455468750 : ℝ) * G6 t + (23425795080056455523343972404140627614260074560546875000 : ℝ) * G8 t + (137974835836622867618853505047666292822265625000000000000 : ℝ) * G10 t + (9413626956207539507056703362884521484375000000000000000 : ℝ) * G12 t + (4134436059564504671169662475585937500000000000000000000 : ℝ) * G14 t + (163221156051409244537353515625000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 11502817595 := by
  apply spherical_bound u hu Fcap5 280523504036624598154970418314127422907477975034155289 11502817595 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (6628786352206644909765625000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4160119686008631642184556804724969997921102562369844810 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (22057176176107961689444399294825114436715482606878658271 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12875996600739251257518612600222108187772321164455468750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (23425795080056455523343972404140627614260074560546875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (137974835836622867618853505047666292822265625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (9413626956207539507056703362884521484375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (4134436059564504671169662475585937500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (163221156051409244537353515625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (2716235756855262144360000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * t^2 * (t^2 - ((1400737 : ℝ) / 100000000))^2 * (t^2 - ((5723091 : ℝ) / 100000000))^2 * (t^2 - ((13312541 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (114274611471555946747260903606287550953889281232720154842409 : ℝ) + (1698580312962849372784393616916374199381324084620601309883360 : ℝ) * G2 t + (9012035296949214139221326162147908173400715504179905373790951 : ℝ) * G4 t + (5263339187229072030144046054137724186244872974299029843750000 : ℝ) * G6 t + (9579956302327222521211397892843577906125216834140625000000000 : ℝ) * G8 t + (56449360213164338550494662499175683874375000000000000000000000 : ℝ) * G10 t + (3853170832015842941653510200050781250000000000000000000000000 : ℝ) * G12 t + (1693168137802628488427207031250000000000000000000000000000000 : ℝ) * G14 t + (66882098288551025390625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 11564963835 := by
  apply spherical_bound u hu Fcap6 114274611471555946747260903606287550953889281232720154842409 11564963835 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (2716235756855262144360000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1698580312962849372784393616916374199381324084620601309883360 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (9012035296949214139221326162147908173400715504179905373790951 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (5263339187229072030144046054137724186244872974299029843750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (9579956302327222521211397892843577906125216834140625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (56449360213164338550494662499175683874375000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (3853170832015842941653510200050781250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1693168137802628488427207031250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (66882098288551025390625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (663408408334565822500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * t^2 * (t^2 - ((175409 : ℝ) / 12500000))^2 * (t^2 - ((5727367 : ℝ) / 100000000))^2 * (t^2 - ((13320889 : ℝ) / 100000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (27746704855079245852728144217639270964416485475977238411 : ℝ) + (413394670198495239897677237087437093583475713175980743815 : ℝ) * G2 t + (2194846185464432988571783423687733919257359837566409755404 : ℝ) * G4 t + (1282486982495367947640890124111118555939599316309218750000 : ℝ) * G6 t + (2335298343481405068962860853320134711611939194335937500000 : ℝ) * G8 t + (13766538895505961863227444241999735625000000000000000000000 : ℝ) * G10 t + (940114337313983698011446592285156250000000000000000000000 : ℝ) * G12 t + (413309786716743453925781250000000000000000000000000000000 : ℝ) * G14 t + (16335160252456665039062500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 11627674699 := by
  apply spherical_bound u hu Fcap7 27746704855079245852728144217639270964416485475977238411 11627674699 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (663408408334565822500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (413394670198495239897677237087437093583475713175980743815 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2194846185464432988571783423687733919257359837566409755404 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1282486982495367947640890124111118555939599316309218750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2335298343481405068962860853320134711611939194335937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13766538895505961863227444241999735625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (940114337313983698011446592285156250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (413309786716743453925781250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (16335160252456665039062500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (108736245636528005953600000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * t^2 * (t^2 - ((1404819 : ℝ) / 100000000))^2 * (t^2 - ((1146729 : ℝ) / 20000000))^2 * (t^2 - ((13329239 : ℝ) / 100000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (4520999875176261371308195164258976218126736858102914000449 : ℝ) + (67515398174335497650384130928257850140600727530237342824960 : ℝ) * G2 t + (358703611494608035058607037572275721879579045658273210074511 : ℝ) * G4 t + (209697085996483389301738871751956112423035875662852756250000 : ℝ) * G6 t + (382006363069783767208054917830430415876614864665625000000000 : ℝ) * G8 t + (2252905856567059312936670521170492115225000000000000000000000 : ℝ) * G10 t + (153922192407679021985257440474531250000000000000000000000000 : ℝ) * G12 t + (67704731465162022551967968750000000000000000000000000000000 : ℝ) * G14 t + (2677421593407666015625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 11690958841 := by
  apply spherical_bound u hu Fcap8 4520999875176261371308195164258976218126736858102914000449 11690958841 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (108736245636528005953600000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (67515398174335497650384130928257850140600727530237342824960 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (358703611494608035058607037572275721879579045658273210074511 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (209697085996483389301738871751956112423035875662852756250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (382006363069783767208054917830430415876614864665625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2252905856567059312936670521170492115225000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (153922192407679021985257440474531250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (67704731465162022551967968750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2677421593407666015625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (84984114311866180125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((43949 : ℝ) / 3125000))^2 * (t^2 - ((229517 : ℝ) / 4000000))^2 * (t^2 - ((13337591 : ℝ) / 100000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (3512669189429256372285281051281194118431002889917707 : ℝ) + (52583161311721169361427168955975920033637247914432405 : ℝ) * G2 t + (279569080659672632865496292789201388904611761913577198 : ℝ) * G4 t + (163514711419639414899209855037276197752466324813359375 : ℝ) * G6 t + (298003724174419075621520030875715219060835221435546875 : ℝ) * G8 t + (1758244062542714205539546805243693957031250000000000000 : ℝ) * G10 t + (120179570562679140923662190844726562500000000000000000 : ℝ) * G12 t + (52887842284982238609130859375000000000000000000000000 : ℝ) * G14 t + (2092570894123077392578125000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 11754824121 := by
  apply spherical_bound u hu Fcap9 3512669189429256372285281051281194118431002889917707 11754824121 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (84984114311866180125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (52583161311721169361427168955975920033637247914432405 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (279569080659672632865496292789201388904611761913577198 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (163514711419639414899209855037276197752466324813359375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (298003724174419075621520030875715219060835221435546875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1758244062542714205539546805243693957031250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (120179570562679140923662190844726562500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (52887842284982238609130859375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2092570894123077392578125000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (2092751839798411118800000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * t^2 * (t^2 - ((703959 : ℝ) / 50000000))^2 * (t^2 - ((5744209 : ℝ) / 100000000))^2 * (t^2 - ((2669189 : ℝ) / 20000000))^2
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (85986289757473429728817523557508948242164862929175870573 : ℝ) + (1290235474689297379531537232192295609614436394563042186920 : ℝ) * G2 t + (6864456285733262150482413676173934406522202335302131941347 : ℝ) * G4 t + (4016815134788198978551846531891864197529158628702403125000 : ℝ) * G6 t + (7323785491144528645206010298804969247249172467968750000000 : ℝ) * G8 t + (43229801822308140162507606295932797993750000000000000000000 : ℝ) * G10 t + (2956222882977352506046241453984375000000000000000000000000 : ℝ) * G12 t + (1301623535298617827810937500000000000000000000000000000000 : ℝ) * G14 t + (51530002095617675781250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 11819279319 := by
  apply spherical_bound u hu Fcap10 85986289757473429728817523557508948242164862929175870573 11819279319 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (2092751839798411118800000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1290235474689297379531537232192295609614436394563042186920 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (6864456285733262150482413676173934406522202335302131941347 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4016815134788198978551846531891864197529158628702403125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7323785491144528645206010298804969247249172467968750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (43229801822308140162507606295932797993750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2956222882977352506046241453984375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1301623535298617827810937500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (51530002095617675781250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (4252598972168515969000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * t^2 * (t^2 - ((1409469 : ℝ) / 100000000))^2 * (t^2 - ((2874247 : ℝ) / 50000000))^2 * (t^2 - ((133543 : ℝ) / 1000000))^2
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (173695010518843686486348638926750328419159978863770141 : ℝ) + (2612664857014563855096852166826843011303938602530393640 : ℝ) * G2 t + (13910142295880335013993865759386879329160800608958810999 : ℝ) * G4 t + (8143640730992530816673979280892562716076904889245937500 : ℝ) * G6 t + (14854538346527739431355275451406314733696700492187500000 : ℝ) * G8 t + (87718646177193028064306255780637577984375000000000000000 : ℝ) * G10 t + (6001216458805859577807111736621093750000000000000000000 : ℝ) * G12 t + (2643596430878440075054199218750000000000000000000000000 : ℝ) * G14 t + (104712097144195556640625000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 11884332525 := by
  apply spherical_bound u hu Fcap11 173695010518843686486348638926750328419159978863770141 11884332525 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (4252598972168515969000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2612664857014563855096852166826843011303938602530393640 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (13910142295880335013993865759386879329160800608958810999 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (8143640730992530816673979280892562716076904889245937500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (14854538346527739431355275451406314733696700492187500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (87718646177193028064306255780637577984375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6001216458805859577807111736621093750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2643596430878440075054199218750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (104712097144195556640625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (108909980373178602446400000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * t^2 * (t^2 - ((1411021 : ℝ) / 100000000))^2 * (t^2 - ((1150957 : ℝ) / 20000000))^2 * (t^2 - ((13362657 : ℝ) / 100000000))^2
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (4421752750825406391057246349060496788157189343805757889121 : ℝ) + (66671001334543994365616529586536089826533714359903698067840 : ℝ) * G2 t + (355206254950126376848070583821014387180443674906187721428719 : ℝ) * G4 t + (208053911825678074119580979742371870665659136018642956250000 : ℝ) * G6 t + (379669286700156464646285945372142322122245706040625000000000 : ℝ) * G8 t + (2242995966743443370937711225232234801425000000000000000000000 : ℝ) * G10 t + (153524768959680790564099795704531250000000000000000000000000 : ℝ) * G12 t + (67663985804981098932617968750000000000000000000000000000000 : ℝ) * G14 t + (2681699478235400390625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 11949992848 := by
  apply spherical_bound u hu Fcap12 4421752750825406391057246349060496788157189343805757889121 11949992848 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (108909980373178602446400000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (66671001334543994365616529586536089826533714359903698067840 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (355206254950126376848070583821014387180443674906187721428719 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (208053911825678074119580979742371870665659136018642956250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (379669286700156464646285945372142322122245706040625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2242995966743443370937711225232234801425000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (153524768959680790564099795704531250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (67663985804981098932617968750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2681699478235400390625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (1702397433226736860900000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * t^2 * (t^2 - ((706287 : ℝ) / 50000000))^2 * (t^2 - ((2879537 : ℝ) / 50000000))^2 * (t^2 - ((2674203 : ℝ) / 20000000))^2
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (68705402678063073521545638339382583713376632442410891049 : ℝ) + (1038498504866996612504420578832967736837493276378217248960 : ℝ) * G2 t + (5536832664640782876912753363669782052443454512704337607911 : ℝ) * G4 t + (3244653302217315202376589450919149476857998978441206250000 : ℝ) * G6 t + (5923587185320076063223823941201978383244131404687500000000 : ℝ) * G8 t + (35010075841286949006249662667100107056250000000000000000000 : ℝ) * G10 t + (2397378456376165435998816448466796875000000000000000000000 : ℝ) * G12 t + (1057118289206652201106982421875000000000000000000000000000 : ℝ) * G14 t + (41918273171939086914062500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 12016268489 := by
  apply spherical_bound u hu Fcap13 68705402678063073521545638339382583713376632442410891049 12016268489 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (1702397433226736860900000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1038498504866996612504420578832967736837493276378217248960 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5536832664640782876912753363669782052443454512704337607911 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3244653302217315202376589450919149476857998978441206250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5923587185320076063223823941201978383244131404687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (35010075841286949006249662667100107056250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2397378456376165435998816448466796875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1057118289206652201106982421875000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (41918273171939086914062500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (1663160701713740215454101562500000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((88383 : ℝ) / 6250000))^2 * (t^2 - ((5765371 : ℝ) / 100000000))^2 * (t^2 - ((836211 : ℝ) / 6250000))^2
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (66717458208128814178897114443511710648357651427994189 : ℝ) + (1010920178425815682366671292386163419236268431777385810 : ℝ) * G2 t + (5393481463680031689750173198301184601943728643884547871 : ℝ) * G4 t + (3162165352737620005478041580477671182998109983839843750 : ℝ) * G6 t + (5775508192282785503411109603781612065264446411132812500 : ℝ) * G8 t + (34149853297454507030691283306363806304931640625000000000 : ℝ) * G10 t + (2339565066951124050887412833392620086669921875000000000 : ℝ) * G12 t + (1032156663044863681755959987640380859375000000000000000 : ℝ) * G14 t + (40952143878135830163955688476562500000000000000000000 : ℝ) * G16 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 12083169370 := by
  apply spherical_bound u hu Fcap14 66717458208128814178897114443511710648357651427994189 12083169370 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (1663160701713740215454101562500000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1010920178425815682366671292386163419236268431777385810 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5393481463680031689750173198301184601943728643884547871 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3162165352737620005478041580477671182998109983839843750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5775508192282785503411109603781612065264446411132812500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (34149853297454507030691283306363806304931640625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2339565066951124050887412833392620086669921875000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1032156663044863681755959987640380859375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (40952143878135830163955688476562500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (20797800528751404082031250000000000000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * t^2 * (t^2 - ((1415683 : ℝ) / 100000000))^2 * (t^2 - ((90151 : ℝ) / 1562500))^2 * (t^2 - ((6693869 : ℝ) / 50000000))^2
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (829291398147774073750921768368841010562674610136697697 : ℝ) + (12597177351901261008264339282626904803055163689685325755 : ℝ) * G2 t + (67257180297050066473683859632509471157345609559685346808 : ℝ) * G4 t + (39451720059667966508357573447296336305634733440509765625 : ℝ) * G6 t + (72087273647236160519751136599166444664207078094482421875 : ℝ) * G8 t + (426424935175175582423581824186577168884277343750000000000 : ℝ) * G10 t + (29226890889529890710052097059249877929687500000000000000 : ℝ) * G12 t + (12900341371051588247728347778320312500000000000000000000 : ℝ) * G14 t + (512105967105031013488769531250000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 12150703336 := by
  apply spherical_bound u hu Fcap15 829291398147774073750921768368841010562674610136697697 12150703336 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (20797800528751404082031250000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (12597177351901261008264339282626904803055163689685325755 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (67257180297050066473683859632509471157345609559685346808 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (39451720059667966508357573447296336305634733440509765625 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (72087273647236160519751136599166444664207078094482421875 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (426424935175175582423581824186577168884277343750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (29226890889529890710052097059249877929687500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (12900341371051588247728347778320312500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (512105967105031013488769531250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (681774086203228794490000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * t^2 * (t^2 - ((1417239 : ℝ) / 100000000))^2 * (t^2 - ((5773959 : ℝ) / 100000000))^2 * (t^2 - ((6698051 : ℝ) / 50000000))^2
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (27021234688477781092959854077090221707054199109985131777361 : ℝ) + (411498483063444548762046917147432587374381896315950472142440 : ℝ) * G2 t + (2198605815355940553503052462026609006858887465246568230990079 : ℝ) * G4 t + (1290288161323289004273205486878323617904055833354214328125000 : ℝ) * G6 t + (2358666097107902832148295216408350440571993879746093750000000 : ℝ) * G8 t + (13958407364849673350237297107819291379531250000000000000000000 : ℝ) * G10 t + (957127325101069589216446400451171875000000000000000000000000 : ℝ) * G12 t + (422665213595906936719238281250000000000000000000000000000000 : ℝ) * G14 t + (16787379861615295410156250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 12218881290 := by
  apply spherical_bound u hu Fcap16 27021234688477781092959854077090221707054199109985131777361 12218881290 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (681774086203228794490000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (411498483063444548762046917147432587374381896315950472142440 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2198605815355940553503052462026609006858887465246568230990079 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1290288161323289004273205486878323617904055833354214328125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2358666097107902832148295216408350440571993879746093750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13958407364849673350237297107819291379531250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (957127325101069589216446400451171875000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (422665213595906936719238281250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (16787379861615295410156250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (10656967169582130450625000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * t^2 * (t^2 - ((354699 : ℝ) / 25000000))^2 * (t^2 - ((2890133 : ℝ) / 50000000))^2 * (t^2 - ((13404467 : ℝ) / 100000000))^2
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (419802651212111359359407825538546709823711623344164324249 : ℝ) + (6409079065102155308854532518578022360465495033995724939460 : ℝ) * G2 t + (34266771786111081897235786431324338343223823496370115302711 : ℝ) * G4 t + (20119695087429133652576649739455998396528348285698398437500 : ℝ) * G6 t + (36795140328747400143606567435943434453715065268554687500000 : ℝ) * G8 t + (217846403057009769400808808672687375009765625000000000000000 : ℝ) * G10 t + (14944699779270221160105383643005371093750000000000000000000 : ℝ) * G12 t + (6602947485779341767339172363281250000000000000000000000000 : ℝ) * G14 t + (262407386359958648681640625000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 12287711281 := by
  apply spherical_bound u hu Fcap17 419802651212111359359407825538546709823711623344164324249 12287711281 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (10656967169582130450625000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (6409079065102155308854532518578022360465495033995724939460 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (34266771786111081897235786431324338343223823496370115302711 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (20119695087429133652576649739455998396528348285698398437500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (36795140328747400143606567435943434453715065268554687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (217846403057009769400808808672687375009765625000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (14944699779270221160105383643005371093750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (6602947485779341767339172363281250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (262407386359958648681640625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (83977571160148759632000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * t^2 * (t^2 - ((284071 : ℝ) / 20000000))^2 * (t^2 - ((1156913 : ℝ) / 20000000))^2 * (t^2 - ((6706417 : ℝ) / 50000000))^2
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (3287990135416916466313378937469513964883054982967853093 : ℝ) + (50326273313283143289020777661532051553765564571627997720 : ℝ) * G2 t + (269269564529826308942868177076969508327204354811832019627 : ℝ) * G4 t + (158178631042018061818608805156650587755279593263384375000 : ℝ) * G6 t + (289403713452746134218541337984645762107615224218750000000 : ℝ) * G8 t + (1714152875903919840556649892483507842500000000000000000000 : ℝ) * G10 t + (117646854988735682583670302271875000000000000000000000000 : ℝ) * G12 t + (52004317345671801018390625000000000000000000000000000000 : ℝ) * G14 t + (2067786698629394531250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 12357204103 := by
  apply spherical_bound u hu Fcap18 3287990135416916466313378937469513964883054982967853093 12357204103 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (83977571160148759632000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (50326273313283143289020777661532051553765564571627997720 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (269269564529826308942868177076969508327204354811832019627 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (158178631042018061818608805156650587755279593263384375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (289403713452746134218541337984645762107615224218750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1714152875903919840556649892483507842500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (117646854988735682583670302271875000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (52004317345671801018390625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2067786698629394531250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (426618554170053602500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((710957 : ℝ) / 50000000))^2 * (t^2 - ((2895439 : ℝ) / 50000000))^2 * (t^2 - ((13421203 : ℝ) / 100000000))^2
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (16600998718933789764806538920761047340489493999320106389 : ℝ) + (254743514192278729477291467721715139125480182161739615060 : ℝ) * G2 t + (1363939568615052367379490626364498758926901752619763258671 : ℝ) * G4 t + (801613042197053159532944174262913640868238423828968750000 : ℝ) * G6 t + (1467271534539705405262198265014601957439856210937500000000 : ℝ) * G8 t + (8694539319860776466939376126175501875000000000000000000000 : ℝ) * G10 t + (597008412800857143293889947998046875000000000000000000000 : ℝ) * G12 t + (264036296168380862835693359375000000000000000000000000000 : ℝ) * G14 t + (10504664037246704101562500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 12427369569 := by
  apply spherical_bound u hu Fcap19 16600998718933789764806538920761047340489493999320106389 12427369569 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (426618554170053602500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (254743514192278729477291467721715139125480182161739615060 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1363939568615052367379490626364498758926901752619763258671 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (801613042197053159532944174262913640868238423828968750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1467271534539705405262198265014601957439856210937500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (8694539319860776466939376126175501875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (597008412800857143293889947998046875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (264036296168380862835693359375000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (10504664037246704101562500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (170715415460221906202500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * t^2 * (t^2 - ((711737 : ℝ) / 50000000))^2 * (t^2 - ((5795181 : ℝ) / 100000000))^2 * (t^2 - ((6714787 : ℝ) / 50000000))^2
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (6602419901358952853758507977259436012548691007262296997889 : ℝ) + (101578816067318890290606525688426292073093662551041305442560 : ℝ) * G2 t + (544266115257294088146323185613214931316805487936426039694671 : ℝ) * G4 t + (320032121206859246486177756511007810345256492301966906250000 : ℝ) * G6 t + (586039147841558627566529615990333189481504389023437500000000 : ℝ) * G8 t + (3474148229463399767566243451878997236562500000000000000000000 : ℝ) * G10 t + (238658187345707446204295805420654296875000000000000000000000 : ℝ) * G12 t + (105601034031522842497359619140625000000000000000000000000000 : ℝ) * G14 t + (4203539831682510375976562500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 12498216919 := by
  apply spherical_bound u hu Fcap20 6602419901358952853758507977259436012548691007262296997889 12498216919 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (170715415460221906202500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (101578816067318890290606525688426292073093662551041305442560 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (544266115257294088146323185613214931316805487936426039694671 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (320032121206859246486177756511007810345256492301966906250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (586039147841558627566529615990333189481504389023437500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3474148229463399767566243451878997236562500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (238658187345707446204295805420654296875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (105601034031522842497359619140625000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4203539831682510375976562500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (9422533671484334544000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * t^2 * (t^2 - ((285007 : ℝ) / 20000000))^2 * (t^2 - ((1159897 : ℝ) / 20000000))^2 * (t^2 - ((6718973 : ℝ) / 50000000))^2
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (362179600646490657250977986707865556401742402704158789 : ℝ) + (5586809556237609563769086536235774693031109227134253560 : ℝ) * G2 t + (29956346310374672087955885735707790789990322217289469771 : ℝ) * G4 t + (17623164828945115352965844216697569359174771547321875000 : ℝ) * G6 t + (32285265695784033241720605324138077528502580468750000000 : ℝ) * G8 t + (191474862005496233345313323439007422500000000000000000000 : ℝ) * G10 t + (13159335021796482945678283246875000000000000000000000000 : ℝ) * G12 t + (5825517678322847922828125000000000000000000000000000000 : ℝ) * G14 t + (232011827969238281250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 12569757747 := by
  apply spherical_bound u hu Fcap21 362179600646490657250977986707865556401742402704158789 12569757747 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (9422533671484334544000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5586809556237609563769086536235774693031109227134253560 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (29956346310374672087955885735707790789990322217289469771 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (17623164828945115352965844216697569359174771547321875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (32285265695784033241720605324138077528502580468750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (191474862005496233345313323439007422500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (13159335021796482945678283246875000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (5825517678322847922828125000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (232011827969238281250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (128343933048615094067382812500000000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * t^2 * (t^2 - ((1426597 : ℝ) / 100000000))^2 * (t^2 - ((362863 : ℝ) / 6250000))^2 * (t^2 - ((168079 : ℝ) / 1250000))^2
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (4902626102216956197355952890891533457772713429806337 : ℝ) + (75822815961756462220043710867768246247158457340375730 : ℝ) * G2 t + (406842236957130626979424948926004445495777529414475643 : ℝ) * G4 t + (239458671770987705349513604390320207854738733077343750 : ℝ) * G6 t + (438874791612288838140779393793533943540022875976562500 : ℝ) * G8 t + (2603987086551799719387091563296788970947265625000000000 : ℝ) * G10 t + (179045880550569937512872278420925140380859375000000000 : ℝ) * G12 t + (79302957060798191356956958770751953125000000000000000 : ℝ) * G14 t + (3160223306549340486526489257812500000000000000000000 : ℝ) * G16 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 12642001825 := by
  apply spherical_bound u hu Fcap22 4902626102216956197355952890891533457772713429806337 12642001825 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (128343933048615094067382812500000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (75822815961756462220043710867768246247158457340375730 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (406842236957130626979424948926004445495777529414475643 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (239458671770987705349513604390320207854738733077343750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (438874791612288838140779393793533943540022875976562500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2603987086551799719387091563296788970947265625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (179045880550569937512872278420925140380859375000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (79302957060798191356956958770751953125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (3160223306549340486526489257812500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (667654211313322090000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * t^2 * (t^2 - ((1428161 : ℝ) / 100000000))^2 * (t^2 - ((5810117 : ℝ) / 100000000))^2 * (t^2 - ((1681837 : ℝ) / 12500000))^2
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (25346061879618657870047056451681556272352801892135371551 : ℝ) + (393042397214420737486370786775878958717865175900444289415 : ℝ) * G2 t + (2110491309941070383927886856420354458585972505615730792864 : ℝ) * G4 t + (1242799802246614042196814277374933113453505053665234375000 : ℝ) * G6 t + (2278760961022542049887927925684757608475413027343750000000 : ℝ) * G8 t + (13526416659958498117749233318817154531250000000000000000000 : ℝ) * G10 t + (930470511726018868165986541015625000000000000000000000000 : ℝ) * G12 t + (412322137557695499062500000000000000000000000000000000000 : ℝ) * G14 t + (16439705011291503906250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 12714959731 := by
  apply spherical_bound u hu Fcap23 25346061879618657870047056451681556272352801892135371551 12714959731 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (667654211313322090000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (393042397214420737486370786775878958717865175900444289415 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2110491309941070383927886856420354458585972505615730792864 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1242799802246614042196814277374933113453505053665234375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2278760961022542049887927925684757608475413027343750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (13526416659958498117749233318817154531250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (930470511726018868165986541015625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (412322137557695499062500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (16439705011291503906250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (7003649067472309824000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((57189 : ℝ) / 4000000))^2 * (t^2 - ((5814427 : ℝ) / 100000000))^2 * (t^2 - ((13463073 : ℝ) / 100000000))^2
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (264227717400406829390092635877352412205827097043641689 : ℝ) + (4108413836069756246951378682162014662888286974519430560 : ℝ) * G2 t + (22076848582663217407871817774317943308593221574044538871 : ℝ) * G4 t + (13006723838783156012177842294868329631471528964313750000 : ℝ) * G6 t + (23859047677920102437334646135753468419889376625000000000 : ℝ) * G8 t + (141684696923071901153430789426208975000000000000000000000 : ℝ) * G10 t + (9750731724948959959857271681250000000000000000000000000 : ℝ) * G12 t + (4322951132608340263281250000000000000000000000000000000 : ℝ) * G14 t + (172451431775390625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 58 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 12788643313 := by
  apply spherical_bound u hu Fcap24 264227717400406829390092635877352412205827097043641689 12788643313 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (7003649067472309824000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4108413836069756246951378682162014662888286974519430560 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (22076848582663217407871817774317943308593221574044538871 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (13006723838783156012177842294868329631471528964313750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (23859047677920102437334646135753468419889376625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (141684696923071901153430789426208975000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (9750731724948959959857271681250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (4322951132608340263281250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (172451431775390625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap24]

end JointDZ.Dim58
