import Submission.BkzMath.JointDZ.Harmonic55
open scoped BigOperators
namespace JointDZ.D55
set_option maxHeartbeats 2000000

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (12014507899845924887742732421875000000000000000000000000000000000000 : ℝ) * (t^2 - ((1002001 : ℝ) / 4004001)) * t^2 * (t^2 - ((14669 : ℝ) / 1250000))^2 * (t^2 - ((1044603 : ℝ) / 20000000))^2 * (t^2 - ((3216717 : ℝ) / 25000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (1259114728279057920489987069140691238530062281710531441762 : ℝ) + (15628680806449414081269755666723829302762825900668676694957 : ℝ) * G2 t + (77195829049191886687282838460587040811048642647056832753195 : ℝ) * G4 t + (42609214299167165421612437400280853728295343791557237500000 : ℝ) * G6 t + (367687340282717677676695485275607013516457714929687500000000 : ℝ) * G8 t + (410586864940391844840591339330151014809296875000000000000000 : ℝ) * G10 t + (1260862296941187963005032376646945312500000000000000000000 : ℝ) * G12 t + (3085689311348373413604679687500000000000000000000000000000 : ℝ) * G14 t + (113856542213644140625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1001 : ℝ) / 2001)) : N ≤ 4765146706 := by
  apply spherical_bound u hu Fcap0 1259114728279057920489987069140691238530062281710531441762 4765146706 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1002001 : ℝ) / 4004001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (12014507899845924887742732421875000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (15628680806449414081269755666723829302762825900668676694957 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (77195829049191886687282838460587040811048642647056832753195 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (42609214299167165421612437400280853728295343791557237500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (367687340282717677676695485275607013516457714929687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (410586864940391844840591339330151014809296875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1260862296941187963005032376646945312500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (3085689311348373413604679687500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (113856542213644140625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (48490926237410009502437788500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((47379 : ℝ) / 4000000))^2 * (t^2 - ((2622131 : ℝ) / 50000000))^2 * (t^2 - ((6447043 : ℝ) / 50000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (5024205452619542435472654998507411038477402719573859120732854 : ℝ) + (62510489832383541593541130367992856594265191389846056626317419 : ℝ) * G2 t + (309113214872529603736073738323138215659740803619098001905584565 : ℝ) * G4 t + (170792935410827658760349987958452020356345109512301160880000000 : ℝ) * G6 t + (1475393194228557139596900476489554189564368532612680000000000000 : ℝ) * G8 t + (1649473272487231379532966848404360395886596000000000000000000000 : ℝ) * G10 t + (5072083168434572140061886470793998000000000000000000000000000 : ℝ) * G12 t + (12431832077602782351140634000000000000000000000000000000000000 : ℝ) * G14 t + (459528533016252700000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 4811955000 := by
  apply spherical_bound u hu Fcap1 5024205452619542435472654998507411038477402719573859120732854 4811955000 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (48490926237410009502437788500000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (62510489832383541593541130367992856594265191389846056626317419 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (309113214872529603736073738323138215659740803619098001905584565 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (170792935410827658760349987958452020356345109512301160880000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1475393194228557139596900476489554189564368532612680000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1649473272487231379532966848404360395886596000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5072083168434572140061886470793998000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (12431832077602782351140634000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (459528533016252700000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (4853938081968608185367727412500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1006009 : ℝ) / 4012009)) * t^2 * (t^2 - ((298599 : ℝ) / 25000000))^2 * (t^2 - ((5267863 : ℝ) / 100000000))^2 * (t^2 - ((2583547 : ℝ) / 20000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (497228092077413478676556339236911230302334254176826411274879694 : ℝ) + (6201739285646357578056884270015385619445397755166985851898801659 : ℝ) * G2 t + (30703964489877630273200007675744245367052336109477692698373921965 : ℝ) * G4 t + (16982448379365333878506656740601419992488636214242731651550000000 : ℝ) * G6 t + (146858245616299381030989587724554344915708858462726125000000000000 : ℝ) * G8 t + (164373827237820098628772463406616806631174950000000000000000000000 : ℝ) * G10 t + (506093554408151610700350350390059700000000000000000000000000000 : ℝ) * G12 t + (1242282085393036755584216700000000000000000000000000000000000000 : ℝ) * G14 t + (45998771713251857500000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1003 : ℝ) / 2003)) : N ≤ 4859402905 := by
  apply spherical_bound u hu Fcap2 497228092077413478676556339236911230302334254176826411274879694 4859402905 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1006009 : ℝ) / 4012009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (4853938081968608185367727412500000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (6201739285646357578056884270015385619445397755166985851898801659 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (30703964489877630273200007675744245367052336109477692698373921965 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16982448379365333878506656740601419992488636214242731651550000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (146858245616299381030989587724554344915708858462726125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (164373827237820098628772463406616806631174950000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (506093554408151610700350350390059700000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1242282085393036755584216700000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (45998771713251857500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (10839062874555752001555404663085937500000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((602183 : ℝ) / 50000000))^2 * (t^2 - ((661153 : ℝ) / 12500000))^2 * (t^2 - ((809063 : ℝ) / 6250000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (1097678009677785701756541834008496418051199348743883019594 : ℝ) + (13724578178123032985524654353927510740235998186961659366809 : ℝ) * G2 t + (68026230694009981277820551919080981802956010773714963847215 : ℝ) * G4 t + (37663848073527222621562012441182602953903311410536937500000 : ℝ) * G6 t + (326050182639516821460396379769873529988940657617187500000000 : ℝ) * G8 t + (365366072996236698242297219031749191684570312500000000000000 : ℝ) * G10 t + (1126425282040623634185489338804931640625000000000000000000 : ℝ) * G12 t + (2769187693983943441071166992187500000000000000000000000000 : ℝ) * G14 t + (102717333911697387695312500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 4907505830 := by
  apply spherical_bound u hu Fcap3 1097678009677785701756541834008496418051199348743883019594 4907505830 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (10839062874555752001555404663085937500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (13724578178123032985524654353927510740235998186961659366809 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (68026230694009981277820551919080981802956010773714963847215 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (37663848073527222621562012441182602953903311410536937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (326050182639516821460396379769873529988940657617187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (365366072996236698242297219031749191684570312500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1126425282040623634185489338804931640625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2769187693983943441071166992187500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (102717333911697387695312500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (486363625753727225446974281250000000000000000000000000000000000000000 : ℝ) * (t^2 - ((40401 : ℝ) / 160801)) * t^2 * (t^2 - ((242877 : ℝ) / 20000000))^2 * (t^2 - ((66383 : ℝ) / 1250000))^2 * (t^2 - ((12972311 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (48690888409001561945109674173824498017894840256618848310846 : ℝ) + (610311300163768874459677638940801637595707572772219303526531 : ℝ) * G2 t + (3028482692161080616143354281802702085376202842837812642715685 : ℝ) * G4 t + (1678477635371612024558205314343740716882125858866004937500000 : ℝ) * G6 t + (14545780489909606916896550746763316396749739184007812500000000 : ℝ) * G8 t + (16318888166530366995455935684630027508137500000000000000000000 : ℝ) * G10 t + (50378075368802234435701524643072250000000000000000000000000 : ℝ) * G12 t + (124037693462035936876293000000000000000000000000000000000000 : ℝ) * G14 t + (4609067732813293750000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((201 : ℝ) / 401)) : N ≤ 4956279742 := by
  apply spherical_bound u hu Fcap4 48690888409001561945109674173824498017894840256618848310846 4956279742 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((40401 : ℝ) / 160801) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (486363625753727225446974281250000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (610311300163768874459677638940801637595707572772219303526531 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3028482692161080616143354281802702085376202842837812642715685 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1678477635371612024558205314343740716882125858866004937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (14545780489909606916896550746763316396749739184007812500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (16318888166530366995455935684630027508137500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (50378075368802234435701524643072250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (124037693462035936876293000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4609067732813293750000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (4868488974878329088447809650000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((1223343 : ℝ) / 100000000))^2 * (t^2 - ((533211 : ℝ) / 10000000))^2 * (t^2 - ((12996029 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (481849308351054349714721348181656898134932647672826518567445446 : ℝ) + (6055732317729029142065283075319681809587936949855645648258685131 : ℝ) * G2 t + (30086534685451285067121529301119864691253811907149272073191239685 : ℝ) * G4 t + (16692361122788819793325211762690583627172328541790190588700000000 : ℝ) * G6 t + (144809022111653577330731320899231019488474435103984500000000000000 : ℝ) * G8 t + (162644124752662377896350043764990586332413600000000000000000000000 : ℝ) * G10 t + (502728982911083923505642985736929200000000000000000000000000000 : ℝ) * G12 t + (1239558668133367844162300400000000000000000000000000000000000000 : ℝ) * G14 t + (46136664531387430000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 5005739598 := by
  apply spherical_bound u hu Fcap5 481849308351054349714721348181656898134932647672826518567445446 5005739598 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (4868488974878329088447809650000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (6055732317729029142065283075319681809587936949855645648258685131 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (30086534685451285067121529301119864691253811907149272073191239685 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16692361122788819793325211762690583627172328541790190588700000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (144809022111653577330731320899231019488474435103984500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (162644124752662377896350043764990586332413600000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (502728982911083923505642985736929200000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1239558668133367844162300400000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (46136664531387430000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (216593071641060849868618485000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1014049 : ℝ) / 4028049)) * t^2 * (t^2 - ((1232341 : ℝ) / 100000000))^2 * (t^2 - ((5353633 : ℝ) / 100000000))^2 * (t^2 - ((13023387 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (21190283211547084103129537362453856750330976768059504800271301726 : ℝ) + (267000752720544367881771424591981768820358358283541382055397702211 : ℝ) * G2 t + (1328061070745033684127613595501776239385322179527044114040126400485 : ℝ) * G4 t + (737574106979207628635583133424725829279439537653982447357000000000 : ℝ) * G6 t + (6405369944217116871237405183136051062224922890258350000000000000000 : ℝ) * G8 t + (7202694429108771984385086406173375023143020000000000000000000000000 : ℝ) * G10 t + (22292809507694591333180031177007380000000000000000000000000000000 : ℝ) * G12 t + (55049857046770766845845180000000000000000000000000000000000000000 : ℝ) * G14 t + (2052563318452647000000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1007 : ℝ) / 2007)) : N ≤ 5055902640 := by
  apply spherical_bound u hu Fcap6 21190283211547084103129537362453856750330976768059504800271301726 5055902640 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1014049 : ℝ) / 4028049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (216593071641060849868618485000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (267000752720544367881771424591981768820358358283541382055397702211 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1328061070745033684127613595501776239385322179527044114040126400485 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (737574106979207628635583133424725829279439537653982447357000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6405369944217116871237405183136051062224922890258350000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (7202694429108771984385086406173375023143020000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (22292809507694591333180031177007380000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (55049857046770766845845180000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2052563318452647000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (476386881706434800318170078125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((620689 : ℝ) / 50000000))^2 * (t^2 - ((5375211 : ℝ) / 100000000))^2 * (t^2 - ((3261787 : ℝ) / 25000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (46072697114377249487404572913631157523142134854164306409950709 : ℝ) + (582103359408191563398202441263709863967332131148028198994128074 : ℝ) * G2 t + (2898930284854992294723894944078698430361008385609983848834177365 : ℝ) * G4 t + (1611685803058784978724864089853449470390636277476348991250000000 : ℝ) * G6 t + (14011204427574198370340577369626358625885425498065625000000000000 : ℝ) * G8 t + (15773065145988452071437530088453655060349062500000000000000000000 : ℝ) * G10 t + (48880071056034858031731818852233437500000000000000000000000000 : ℝ) * G12 t + (120877901011365812039663437500000000000000000000000000000000000 : ℝ) * G14 t + (4514522239211359375000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 5106785667 := by
  apply spherical_bound u hu Fcap7 46072697114377249487404572913631157523142134854164306409950709 5106785667 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (476386881706434800318170078125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (582103359408191563398202441263709863967332131148028198994128074 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2898930284854992294723894944078698430361008385609983848834177365 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1611685803058784978724864089853449470390636277476348991250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (14011204427574198370340577369626358625885425498065625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (15773065145988452071437530088453655060349062500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (48880071056034858031731818852233437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (120877901011365812039663437500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4514522239211359375000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (64250811120110510369608509375000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1018081 : ℝ) / 4036081)) * t^2 * (t^2 - ((625227 : ℝ) / 50000000))^2 * (t^2 - ((539451 : ℝ) / 10000000))^2 * (t^2 - ((6537281 : ℝ) / 50000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (6142132179252316388935874082487710660068583036875929340512026 : ℝ) + (77813136525683441166344915453315888191021908990296063455036761 : ℝ) * G2 t + (387974361873246828204067154206672129857865878109394102614524735 : ℝ) * G4 t + (215918166434913074581647885473627457337921770714094793700000000 : ℝ) * G6 t + (1879066133040622484802723769310488411815396301414500000000000000 : ℝ) * G8 t + (2117800812693541016008089822659642127452700000000000000000000000 : ℝ) * G10 t + (6571520698907011363064836765720550000000000000000000000000000 : ℝ) * G12 t + (16275139200209182911693075000000000000000000000000000000000000 : ℝ) * G14 t + (608878470057983125000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1009 : ℝ) / 2009)) : N ≤ 5158405608 := by
  apply spherical_bound u hu Fcap8 6142132179252316388935874082487710660068583036875929340512026 5158405608 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1018081 : ℝ) / 4036081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (64250811120110510369608509375000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (77813136525683441166344915453315888191021908990296063455036761 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (387974361873246828204067154206672129857865878109394102614524735 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (215918166434913074581647885473627457337921770714094793700000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1879066133040622484802723769310488411815396301414500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2117800812693541016008089822659642127452700000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6571520698907011363064836765720550000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (16275139200209182911693075000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (608878470057983125000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (2172410685016617075795765000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((1259571 : ℝ) / 100000000))^2 * (t^2 - ((5416191 : ℝ) / 100000000))^2 * (t^2 - ((13098367 : ℝ) / 100000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (205273744598834437629404448386391287507290108330082973713633286 : ℝ) + (2607827442742336955994916731353395126286829161399923364196286371 : ℝ) * G2 t + (13018514291655666433243107231643640805096123552155528215482653085 : ℝ) * G4 t + (7252745627526277561467405921884755819652610617727137565000000000 : ℝ) * G6 t + (63184712011108110889725381502695104918326468589550000000000000000 : ℝ) * G8 t + (71292777826273109965455009878022502786380000000000000000000000000 : ℝ) * G10 t + (221499928929096843266053173316340000000000000000000000000000000 : ℝ) * G12 t + (549362134692031610929980000000000000000000000000000000000000000 : ℝ) * G14 t + (20587041177703000000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 55 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 5210781317 := by
  apply spherical_bound u hu Fcap9 205273744598834437629404448386391287507290108330082973713633286 5210781317 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (2172410685016617075795765000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2607827442742336955994916731353395126286829161399923364196286371 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (13018514291655666433243107231643640805096123552155528215482653085 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7252745627526277561467405921884755819652610617727137565000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (63184712011108110889725381502695104918326468589550000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (71292777826273109965455009878022502786380000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (221499928929096843266053173316340000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (549362134692031610929980000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (20587041177703000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap9]

end JointDZ.D55
