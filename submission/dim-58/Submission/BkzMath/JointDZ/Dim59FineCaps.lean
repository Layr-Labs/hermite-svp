import Submission.BkzMath.JointDZ.Dim59Harmonic
open scoped BigOperators
namespace JointDZ.Dim59
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (892188639098438297555597598281250000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((88883 : ℝ) / 6250000))^2 * (t^2 - ((5773313 : ℝ) / 100000000))^2 * (t^2 - ((2669523 : ℝ) / 20000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (28140588014405179892119133078883383647765433697698976064954698 : ℝ) + (451734161243858596058475897953450554805786744012475804297948399 : ℝ) * G2 t + (2453428468650490474207225442899274226686494627976246294190493701 : ℝ) * G4 t + (7282344793425055137506738005901739402507428372201752278457500000 : ℝ) * G6 t + (1920641924639936924768335751031288031899783293505754687500000000 : ℝ) * G8 t + (764795139237455706268132983921736077146168000000000000000000000 : ℝ) * G10 t + (582118288896398379748553900143546368750000000000000000000000000 : ℝ) * G12 t + (139692201341786682648271030000000000000000000000000000000000000 : ℝ) * G14 t + (84017395001257237406250000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 15402621463 := by
  apply spherical_bound u hu Fcap0 28140588014405179892119133078883383647765433697698976064954698 15402621463 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (892188639098438297555597598281250000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (451734161243858596058475897953450554805786744012475804297948399 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2453428468650490474207225442899274226686494627976246294190493701 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7282344793425055137506738005901739402507428372201752278457500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1920641924639936924768335751031288031899783293505754687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (764795139237455706268132983921736077146168000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (582118288896398379748553900143546368750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (139692201341786682648271030000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (84017395001257237406250000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (1904097021581938209851906172000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((1423691 : ℝ) / 100000000))^2 * (t^2 - ((46221 : ℝ) / 800000))^2 * (t^2 - ((3338999 : ℝ) / 25000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (59661320152533215596013426720164016829819247484675403018774 : ℝ) + (960593392417750012895496624695891851799396575249535118188037 : ℝ) * G2 t + (5221110973247493460589299398751636483651022365391180128369263 : ℝ) * G4 t + (15505290469271711068818874900956501282973418129508200413200000 : ℝ) * G6 t + (4091161291440878366753254229427404987822800270268840000000000 : ℝ) * G8 t + (1629800752376321988963490778793062104784172800000000000000000 : ℝ) * G10 t + (1241075744275281205745416181754431520000000000000000000000000 : ℝ) * G12 t + (297969401610469553429850112000000000000000000000000000000000 : ℝ) * G14 t + (179308797010265759200000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 15497865986 := by
  apply spherical_bound u hu Fcap1 59661320152533215596013426720164016829819247484675403018774 15497865986 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (1904097021581938209851906172000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (960593392417750012895496624695891851799396575249535118188037 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5221110973247493460589299398751636483651022365391180128369263 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15505290469271711068818874900956501282973418129508200413200000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4091161291440878366753254229427404987822800270268840000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1629800752376321988963490778793062104784172800000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1241075744275281205745416181754431520000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (297969401610469553429850112000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (179308797010265759200000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (11905365199749045711093086793750000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((71213 : ℝ) / 5000000))^2 * (t^2 - ((5783943 : ℝ) / 100000000))^2 * (t^2 - ((668219 : ℝ) / 5000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (370554235317217971518291042297711075326780595926783226685486 : ℝ) + (5984085239259033812585851300774036134255673490466920148420093 : ℝ) * G2 t + (32549510745872545946975584108489912059297014623613224401734607 : ℝ) * G4 t + (96711343959200000166064005881066496307851411372723087480000000 : ℝ) * G6 t + (25529197640322892371873007255417424789094527091950000000000000 : ℝ) * G8 t + (10174601104447445121681206294631660075770400000000000000000000 : ℝ) * G10 t + (7751476155069071666917594107399799875000000000000000000000000 : ℝ) * G12 t + (1862001560852241008888954175000000000000000000000000000000000 : ℝ) * G14 t + (1121128118860943488750000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 15594139700 := by
  apply spherical_bound u hu Fcap2 370554235317217971518291042297711075326780595926783226685486 15594139700 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (11905365199749045711093086793750000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5984085239259033812585851300774036134255673490466920148420093 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (32549510745872545946975584108489912059297014623613224401734607 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (96711343959200000166064005881066496307851411372723087480000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (25529197640322892371873007255417424789094527091950000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10174601104447445121681206294631660075770400000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (7751476155069071666917594107399799875000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1862001560852241008888954175000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1121128118860943488750000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (3489294423603019433387887001953125000000000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((44557 : ℝ) / 3125000))^2 * (t^2 - ((2894129 : ℝ) / 50000000))^2 * (t^2 - ((2674553 : ℝ) / 20000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (107882062768601500499044508969482113863235658314684832111317 : ℝ) + (1747488135726309774681211431802373825464127432386478848179546 : ℝ) * G2 t + (9512512281296869876210182298954348877119936443998411852318229 : ℝ) * G4 t + (28277932053057614992883952490635415911982444451184820961250000 : ℝ) * G6 t + (7467909629478751439108016738814852567245082781251171875000000 : ℝ) * G8 t + (2977615331048979959240963889426612241705460937500000000000000 : ℝ) * G10 t + (2269516871936976822884991288116968945312500000000000000000000 : ℝ) * G12 t + (545433399532507264650714882812500000000000000000000000000000 : ℝ) * G14 t + (328586820114387884765625000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 15691459110 := by
  apply spherical_bound u hu Fcap3 107882062768601500499044508969482113863235658314684832111317 15691459110 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (3489294423603019433387887001953125000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1747488135726309774681211431802373825464127432386478848179546 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (9512512281296869876210182298954348877119936443998411852318229 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (28277932053057614992883952490635415911982444451184820961250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7467909629478751439108016738814852567245082781251171875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2977615331048979959240963889426612241705460937500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2269516871936976822884991288116968945312500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (545433399532507264650714882812500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (328586820114387884765625000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (357446570500046870285613482812500000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((1427389 : ℝ) / 100000000))^2 * (t^2 - ((231703 : ℝ) / 4000000))^2 * (t^2 - ((418161 : ℝ) / 3125000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (10977733752100829653329155409357526370506222255153253832858 : ℝ) + (178364294469778749992242921059551604730604492875358264275479 : ℝ) * G2 t + (971681534959050256308478209248274492654097094416258420692621 : ℝ) * G4 t + (2889987714540377788025125518875221365190306691861506535250000 : ℝ) * G6 t + (763552902255088972205705208423902429864147195437921875000000 : ℝ) * G8 t + (304577658161772767503853361484499535507272500000000000000000 : ℝ) * G10 t + (232252687889047492871566584880205437500000000000000000000000 : ℝ) * G12 t + (55844687646498075613303925000000000000000000000000000000000 : ℝ) * G14 t + (33660739881079874062500000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 15789843202 := by
  apply spherical_bound u hu Fcap4 10977733752100829653329155409357526370506222255153253832858 15789843202 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (357446570500046870285613482812500000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (178364294469778749992242921059551604730604492875358264275479 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (971681534959050256308478209248274492654097094416258420692621 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2889987714540377788025125518875221365190306691861506535250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (763552902255088972205705208423902429864147195437921875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (304577658161772767503853361484499535507272500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (232252687889047492871566584880205437500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (55844687646498075613303925000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (33660739881079874062500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (22349338785110275765804635328125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((357239 : ℝ) / 25000000))^2 * (t^2 - ((2898447 : ℝ) / 50000000))^2 * (t^2 - ((13389541 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (681778615827223584235858823482101878845074522233799352465748442 : ℝ) + (11111692287385820218295631617988370865429464866800020541558179671 : ℝ) * G2 t + (60580381082343038184777926337835638433175436018329589349542431229 : ℝ) * G4 t + (180270160806880973712954137506801009785625114950668993160450000000 : ℝ) * G6 t + (47649547315666114873018367250940682969609200968129375000000000000 : ℝ) * G8 t + (19015472693264747071310931708732847119558587500000000000000000000 : ℝ) * G10 t + (14506672230248457196828832346560792812500000000000000000000000000 : ℝ) * G12 t + (3489810490949760490074192312500000000000000000000000000000000000 : ℝ) * G14 t + (2104637004370498040625000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 15889310013 := by
  apply spherical_bound u hu Fcap5 681778615827223584235858823482101878845074522233799352465748442 15889310013 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (22349338785110275765804635328125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (11111692287385820218295631617988370865429464866800020541558179671 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (60580381082343038184777926337835638433175436018329589349542431229 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (180270160806880973712954137506801009785625114950668993160450000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (47649547315666114873018367250940682969609200968129375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (19015472693264747071310931708732847119558587500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (14506672230248457196828832346560792812500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (3489810490949760490074192312500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2104637004370498040625000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (1430929196648407263522806705250000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * t^2 * (t^2 - ((1430523 : ℝ) / 100000000))^2 * (t^2 - ((2900607 : ℝ) / 50000000))^2 * (t^2 - ((13394877 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (43360242988278072461312373499471702124525202767820951227292190362 : ℝ) + (708937905456635510634418948549454105681172460818713490741954797631 : ℝ) * G2 t + (3868407204642402859383880719447421771553519111374937109244962607269 : ℝ) * G4 t + (11517599596773015048407165373741258643318006703396837069730300000000 : ℝ) * G6 t + (3045713204184813539351222356678627038219590178581827500000000000000 : ℝ) * G8 t + (1215940020122913314515408381063248464867428400000000000000000000000 : ℝ) * G10 t + (927993465039530989824984148424840370000000000000000000000000000000 : ℝ) * G12 t + (223335957926899787031109138000000000000000000000000000000000000000 : ℝ) * G14 t + (134750587785030412650000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 15989877484 := by
  apply spherical_bound u hu Fcap6 43360242988278072461312373499471702124525202767820951227292190362 15989877484 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (1430929196648407263522806705250000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (708937905456635510634418948549454105681172460818713490741954797631 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3868407204642402859383880719447421771553519111374937109244962607269 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (11517599596773015048407165373741258643318006703396837069730300000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3045713204184813539351222356678627038219590178581827500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1215940020122913314515408381063248464867428400000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (927993465039530989824984148424840370000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (223335957926899787031109138000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (134750587785030412650000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (18639333661513493810890417500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * t^2 * (t^2 - ((358023 : ℝ) / 25000000))^2 * (t^2 - ((1161107 : ℝ) / 20000000))^2 * (t^2 - ((3350817 : ℝ) / 25000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (560990036281928048735774179370953694355313819521324673725819 : ℝ) + (9201026093721079231054588227753374774176539595651524079920747 : ℝ) * G2 t + (50245551097865266260353914708889155299468634747720980846194928 : ℝ) * G4 t + (149674434122299191127537236654287040293394841298790781440000000 : ℝ) * G6 t + (39597396007797291330045036283098101437889633189600000000000000 : ℝ) * G8 t + (15815369103879827170792346131978559713880000000000000000000000 : ℝ) * G10 t + (12075641148107333073845600037316350000000000000000000000000000 : ℝ) * G12 t + (2907615950773794582690550000000000000000000000000000000000000 : ℝ) * G14 t + (1755265859899415500000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 16091562865 := by
  apply spherical_bound u hu Fcap7 560990036281928048735774179370953694355313819521324673725819 16091562865 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (18639333661513493810890417500000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (9201026093721079231054588227753374774176539595651524079920747 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (50245551097865266260353914708889155299468634747720980846194928 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (149674434122299191127537236654287040293394841298790781440000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (39597396007797291330045036283098101437889633189600000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (15815369103879827170792346131978559713880000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (12075641148107333073845600037316350000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2907615950773794582690550000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1755265859899415500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (1193393806595454027060190614375000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * t^2 * (t^2 - ((716331 : ℝ) / 50000000))^2 * (t^2 - ((5811871 : ℝ) / 100000000))^2 * (t^2 - ((670583 : ℝ) / 5000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (35672764387535948506829495267893194766481546429801514288407646 : ℝ) + (586929594394012655337171180850503295696346931139044447045712173 : ℝ) * G2 t + (3207561770913499076547661734571994069218570850308838688867304527 : ℝ) * G4 t + (9559649183142557931644370947699509380221506842499270756110000000 : ℝ) * G6 t + (2530197622258074111597391806031839087192524268128525000000000000 : ℝ) * G8 t + (1011020134495255968336357937252086918376898500000000000000000000 : ℝ) * G10 t + (772314797764865191219627021727670337500000000000000000000000000 : ℝ) * G12 t + (186056192698079697902008782500000000000000000000000000000000000 : ℝ) * G14 t + (112381882537871639875000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 16194386643 := by
  apply spherical_bound u hu Fcap8 35672764387535948506829495267893194766481546429801514288407646 16194386643 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (1193393806595454027060190614375000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (586929594394012655337171180850503295696346931139044447045712173 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3207561770913499076547661734571994069218570850308838688867304527 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (9559649183142557931644370947699509380221506842499270756110000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2530197622258074111597391806031839087192524268128525000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1011020134495255968336357937252086918376898500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (772314797764865191219627021727670337500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (186056192698079697902008782500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (112381882537871639875000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (895402765487082991818962953125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((1434231 : ℝ) / 100000000))^2 * (t^2 - ((1454049 : ℝ) / 25000000))^2 * (t^2 - ((6710027 : ℝ) / 50000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (26582511504516173765073370564813246562236233084332765613511458 : ℝ) + (438766791902957954968925735749660217279929172847465078700446279 : ℝ) * G2 t + (2399725841517923320727145329720137609236177251143854705636934821 : ℝ) * G4 t + (7155650132018555130274462577734670534684977569331347392550000000 : ℝ) * G6 t + (1894757746863777640304944904426835097445325822564375000000000000 : ℝ) * G8 t + (757440844558606216637446841572386659450037500000000000000000000 : ℝ) * G10 t + (578870631503325697084184584177697812500000000000000000000000000 : ℝ) * G12 t + (139522617518997198304870187500000000000000000000000000000000000 : ℝ) * G14 t + (84320069250339365625000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 16298368141 := by
  apply spherical_bound u hu Fcap9 26582511504516173765073370564813246562236233084332765613511458 16298368141 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (895402765487082991818962953125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (438766791902957954968925735749660217279929172847465078700446279 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2399725841517923320727145329720137609236177251143854705636934821 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7155650132018555130274462577734670534684977569331347392550000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1894757746863777640304944904426835097445325822564375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (757440844558606216637446841572386659450037500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (578870631503325697084184584177697812500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (139522617518997198304870187500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (84320069250339365625000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (573286558319440075196288010900000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * t^2 * (t^2 - ((717901 : ℝ) / 50000000))^2 * (t^2 - ((5820523 : ℝ) / 100000000))^2 * (t^2 - ((268569 : ℝ) / 2000000))^2
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (16902865154863324826530614666749233780226893611194956894157418 : ℝ) + (279897309295378587367891175890781199912581276033598030989646759 : ℝ) * G2 t + (1532026250991508695092488540756104685558729347784712775199489341 : ℝ) * G4 t + (4570612363226895138731634463194711622551182749334765701104000000 : ℝ) * G6 t + (1210796500684258118009228345388699604097702254853208000000000000 : ℝ) * G8 t + (484234710045689852494128268299844526836148000000000000000000000 : ℝ) * G10 t + (370243158627834752782214227154213178000000000000000000000000000 : ℝ) * G12 t + (89281934098151078655228130000000000000000000000000000000000000 : ℝ) * G14 t + (53986389322226464740000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 16403528779 := by
  apply spherical_bound u hu Fcap10 16902865154863324826530614666749233780226893611194956894157418 16403528779 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (573286558319440075196288010900000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (279897309295378587367891175890781199912581276033598030989646759 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1532026250991508695092488540756104685558729347784712775199489341 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4570612363226895138731634463194711622551182749334765701104000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1210796500684258118009228345388699604097702254853208000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (484234710045689852494128268299844526836148000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (370243158627834752782214227154213178000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (89281934098151078655228130000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (53986389322226464740000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (5600736253798230608255338453125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * t^2 * (t^2 - ((718687 : ℝ) / 50000000))^2 * (t^2 - ((1456213 : ℝ) / 25000000))^2 * (t^2 - ((13436847 : ℝ) / 100000000))^2
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (163995118307620995241830954538322171462376472779304474927154337 : ℝ) + (2724471797553722303300098682039074069635359484032401985950306806 : ℝ) * G2 t + (14924169647610334218990008921083840275514611935950585903773152469 : ℝ) * G4 t + (44547080849182633707884072116929697379477014844723113392750000000 : ℝ) * G6 t + (11806148979928081021695215012907741520900874774289375000000000000 : ℝ) * G8 t + (4723705402655022898331347437148530033650987500000000000000000000 : ℝ) * G10 t + (3613369157775726187669448396457692812500000000000000000000000000 : ℝ) * G12 t + (871771036393951617542033187500000000000000000000000000000000000 : ℝ) * G14 t + (527421275627013665625000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 16509889267 := by
  apply spherical_bound u hu Fcap11 163995118307620995241830954538322171462376472779304474927154337 16509889267 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (5600736253798230608255338453125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2724471797553722303300098682039074069635359484032401985950306806 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (14924169647610334218990008921083840275514611935950585903773152469 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (44547080849182633707884072116929697379477014844723113392750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11806148979928081021695215012907741520900874774289375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4723705402655022898331347437148530033650987500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (3613369157775726187669448396457692812500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (871771036393951617542033187500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (527421275627013665625000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (57374427212022933203131223010000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * t^2 * (t^2 - ((287589 : ℝ) / 20000000))^2 * (t^2 - ((2914591 : ℝ) / 50000000))^2 * (t^2 - ((13442183 : ℝ) / 100000000))^2
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (1668503208710706937334965332575638608783878605218186089846382762 : ℝ) + (27812291395237306093400807528085175964850005076157909311107418831 : ℝ) * G2 t + (152485923724299276548447420622685368974675926274083553301321036069 : ℝ) * G4 t + (455406056494907634186702609029016321127610289283782730080060000000 : ℝ) * G6 t + (120748016222534857728859835263475016216919807068662700000000000000 : ℝ) * G8 t + (48331226277315339472254537071405974724258960000000000000000000000 : ℝ) * G10 t + (36985054182799661077019047593192421200000000000000000000000000000 : ℝ) * G12 t + (8926690218199567133993654800000000000000000000000000000000000000 : ℝ) * G14 t + (5402949222615639786000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 16617470079 := by
  apply spherical_bound u hu Fcap12 1668503208710706937334965332575638608783878605218186089846382762 16617470079 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (57374427212022933203131223010000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (27812291395237306093400807528085175964850005076157909311107418831 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (152485923724299276548447420622685368974675926274083553301321036069 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (455406056494907634186702609029016321127610289283782730080060000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (120748016222534857728859835263475016216919807068662700000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (48331226277315339472254537071405974724258960000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (36985054182799661077019047593192421200000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (8926690218199567133993654800000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (5402949222615639786000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (7473609342621245161903446984375000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * t^2 * (t^2 - ((719759 : ℝ) / 50000000))^2 * (t^2 - ((2916757 : ℝ) / 50000000))^2 * (t^2 - ((6725291 : ℝ) / 50000000))^2
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (215828313641693063418095443833172126589876120790001306710267534 : ℝ) + (3609574492736341969747455005019183480875862366644835624881305917 : ℝ) * G2 t + (19805739421370522970970541790161974592465308179796426840271038383 : ℝ) * G4 t + (59180880729309948129593033912577328196639857880664092522100000000 : ℝ) * G6 t + (15698387601787507954674675054237455491376976563817500000000000000 : ℝ) * G8 t + (6286266228486887221044237354106703320532300000000000000000000000 : ℝ) * G10 t + (4812710684665257358941147517389521250000000000000000000000000000 : ℝ) * G12 t + (1162164759049887997384127875000000000000000000000000000000000000 : ℝ) * G14 t + (703789715209336721875000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 16726289323 := by
  apply spherical_bound u hu Fcap13 215828313641693063418095443833172126589876120790001306710267534 16726289323 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (7473609342621245161903446984375000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3609574492736341969747455005019183480875862366644835624881305917 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (19805739421370522970970541790161974592465308179796426840271038383 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (59180880729309948129593033912577328196639857880664092522100000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (15698387601787507954674675054237455491376976563817500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (6286266228486887221044237354106703320532300000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4812710684665257358941147517389521250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1162164759049887997384127875000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (703789715209336721875000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (281471651258914560536256937500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((360273 : ℝ) / 25000000))^2 * (t^2 - ((5837847 : ℝ) / 100000000))^2 * (t^2 - ((13458983 : ℝ) / 100000000))^2
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (8071750732810322631571488397948849724235333569806757556220302 : ℝ) + (135445959885584367019490586699103291639357703684810843241535101 : ℝ) * G2 t + (743779074135099527514846074218667559205954828655945425035314799 : ℝ) * G4 t + (2223595613892267204133534617925152594276261932910316339350000000 : ℝ) * G6 t + (590094981288444317881563247534406428088925639195625000000000000 : ℝ) * G8 t + (236401165267862151223184225724248953316050000000000000000000000 : ℝ) * G10 t + (181069463693417839095231673784572500000000000000000000000000000 : ℝ) * G12 t + (43745865634277222743008500000000000000000000000000000000000000 : ℝ) * G14 t + (26506182514690287500000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 16836373223 := by
  apply spherical_bound u hu Fcap14 8071750732810322631571488397948849724235333569806757556220302 16836373223 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (281471651258914560536256937500000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (135445959885584367019490586699103291639357703684810843241535101 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (743779074135099527514846074218667559205954828655945425035314799 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2223595613892267204133534617925152594276261932910316339350000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (590094981288444317881563247534406428088925639195625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (236401165267862151223184225724248953316050000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (181069463693417839095231673784572500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (43745865634277222743008500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (26506182514690287500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (12822124671536865116309163000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * t^2 * (t^2 - ((1442667 : ℝ) / 100000000))^2 * (t^2 - ((5842181 : ℝ) / 100000000))^2 * (t^2 - ((6733693 : ℝ) / 50000000))^2
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (365118352517249272522354782043514301131553555973285652332715811 : ℝ) + (6147460312570321758184678275399610335148972158948528516656264943 : ℝ) * G2 t + (33784482167905504914870667333202845384087937922029992558323549132 : ℝ) * G4 t + (101053366018316779977440753609583932059075188705324749694000000000 : ℝ) * G6 t + (26829306812405667069103566267981925957093695626610000000000000000 : ℝ) * G8 t + (10752938743517533313223228692359951380507200000000000000000000000 : ℝ) * G10 t + (8239891028905179858348673925401080000000000000000000000000000000 : ℝ) * G12 t + (1991715164244562379054536000000000000000000000000000000000000000 : ℝ) * G14 t + (1207459348924771800000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 16947744541 := by
  apply spherical_bound u hu Fcap15 365118352517249272522354782043514301131553555973285652332715811 16947744541 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (12822124671536865116309163000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (6147460312570321758184678275399610335148972158948528516656264943 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (33784482167905504914870667333202845384087937922029992558323549132 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (101053366018316779977440753609583932059075188705324749694000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (26829306812405667069103566267981925957093695626610000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10752938743517533313223228692359951380507200000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (8239891028905179858348673925401080000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1991715164244562379054536000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1207459348924771800000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (1981587060907962722704288890000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * t^2 * (t^2 - ((1443239 : ℝ) / 100000000))^2 * (t^2 - ((5846517 : ℝ) / 100000000))^2 * (t^2 - ((1347579 : ℝ) / 10000000))^2
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (56030129455700398322282413081503539413527622677994923443602098 : ℝ) + (946602783291987020328146434043556781345938289600852841025057099 : ℝ) * G2 t + (5206449032837166795595258813667103047769975056103507740601455001 : ℝ) * G4 t + (15581076582626923168732936453386556899174899649429549823020000000 : ℝ) * G6 t + (4138549656073236583320766825635332771707971322892700000000000000 : ℝ) * G8 t + (1659411266128597959083781513834079481362784000000000000000000000 : ℝ) * G10 t + (1272165368194417899703759854845230800000000000000000000000000000 : ℝ) * G12 t + (307650306772375334439009520000000000000000000000000000000000000 : ℝ) * G14 t + (186606033219523554000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 17060425758 := by
  apply spherical_bound u hu Fcap16 56030129455700398322282413081503539413527622677994923443602098 17060425758 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (1981587060907962722704288890000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (946602783291987020328146434043556781345938289600852841025057099 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5206449032837166795595258813667103047769975056103507740601455001 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15581076582626923168732936453386556899174899649429549823020000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4138549656073236583320766825635332771707971322892700000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1659411266128597959083781513834079481362784000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1272165368194417899703759854845230800000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (307650306772375334439009520000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (186606033219523554000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (147171675060111001757374458777600000000000000000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * t^2 * (t^2 - ((288963 : ℝ) / 20000000))^2 * (t^2 - ((1170171 : ℝ) / 20000000))^2 * (t^2 - ((107849 : ℝ) / 800000))^2
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (4132136604671637107212516059408350964180913439059543057218 : ℝ) + (70054450558647674272625284484571845189221098844964569224159 : ℝ) * G2 t + (385648522476446689348978546368645554656490504934083955766941 : ℝ) * G4 t + (1154751086700075399396468963013369429084974266650738929600000 : ℝ) * G6 t + (306854484572077419745301208250547922421039832446080000000000 : ℝ) * G8 t + (123087483769419620173798415835668577766369280000000000000000 : ℝ) * G10 t + (94400906165482595233150223074718668800000000000000000000000 : ℝ) * G12 t + (22838651304202179980981364736000000000000000000000000000000 : ℝ) * G14 t + (13859155132278873231360000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 17174440199 := by
  apply spherical_bound u hu Fcap17 4132136604671637107212516059408350964180913439059543057218 17174440199 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (147171675060111001757374458777600000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (70054450558647674272625284484571845189221098844964569224159 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (385648522476446689348978546368645554656490504934083955766941 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1154751086700075399396468963013369429084974266650738929600000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (306854484572077419745301208250547922421039832446080000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (123087483769419620173798415835668577766369280000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (94400906165482595233150223074718668800000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (22838651304202179980981364736000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (13859155132278873231360000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (5751185094055997903021511069000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * t^2 * (t^2 - ((1446393 : ℝ) / 100000000))^2 * (t^2 - ((5855193 : ℝ) / 100000000))^2 * (t^2 - ((13489531 : ℝ) / 100000000))^2
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (160326017991582931875665404911079422415454121506063237852958541722 : ℝ) + (2727524617071678043319438629163258867091831006016620099731680999311 : ℝ) * G2 t + (15026947791079092153095410610381449172525426606462231219615722457589 : ℝ) * G4 t + (45018369488942719556147929941189641356828387495176184357737000000000 : ℝ) * G6 t + (11968139972840714904695004073763352966756462996174930000000000000000 : ℝ) * G8 t + (4802841862538398496805164592788946914205519200000000000000000000000 : ℝ) * G10 t + (3685186404823703201116650150632608860000000000000000000000000000000 : ℝ) * G12 t + (892006472789064962900254684000000000000000000000000000000000000000 : ℝ) * G14 t + (541589041372373303400000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 17289809521 := by
  apply spherical_bound u hu Fcap18 160326017991582931875665404911079422415454121506063237852958541722 17289809521 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (5751185094055997903021511069000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2727524617071678043319438629163258867091831006016620099731680999311 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (15026947791079092153095410610381449172525426606462231219615722457589 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (45018369488942719556147929941189641356828387495176184357737000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11968139972840714904695004073763352966756462996174930000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4802841862538398496805164592788946914205519200000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (3685186404823703201116650150632608860000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (892006472789064962900254684000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (541589041372373303400000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (143836927192358189661616290000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((289393 : ℝ) / 20000000))^2 * (t^2 - ((2929767 : ℝ) / 50000000))^2 * (t^2 - ((13497939 : ℝ) / 100000000))^2
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (3981135056634060265423511270257741435779780663801840945823317 : ℝ) + (67966661223754430913213315086442092230651371206574967747617546 : ℝ) * G2 t + (374759824615238116517551761222674650929737424551220903981794229 : ℝ) * G4 t + (1123297905426891789934058159185825980160054134458547777180000000 : ℝ) * G6 t + (298761165984793847883683654173214149151618900064300000000000000 : ℝ) * G8 t + (119945540963666606355851065776171226858864000000000000000000000 : ℝ) * G10 t + (92074790059251559409977868755544400000000000000000000000000000 : ℝ) * G12 t + (22297573625609087878414160000000000000000000000000000000000000 : ℝ) * G14 t + (13545121959745194000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 17406562348 := by
  apply spherical_bound u hu Fcap19 3981135056634060265423511270257741435779780663801840945823317 17406562348 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (143836927192358189661616290000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (67966661223754430913213315086442092230651371206574967747617546 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (374759824615238116517551761222674650929737424551220903981794229 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1123297905426891789934058159185825980160054134458547777180000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (298761165984793847883683654173214149151618900064300000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (119945540963666606355851065776171226858864000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (92074790059251559409977868755544400000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (22297573625609087878414160000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (13545121959745194000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (359735596121910941029803836812500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * t^2 * (t^2 - ((1448543 : ℝ) / 100000000))^2 * (t^2 - ((1465969 : ℝ) / 25000000))^2 * (t^2 - ((13506349 : ℝ) / 100000000))^2
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (9885201541404668752164544037658923193555657148127872254296023818 : ℝ) + (169358041106832921708454376683228808938294431798285232143607744959 : ℝ) * G2 t + (934567601370962766154056321522580280677775339944005892752161721141 : ℝ) * G4 t + (2802691336081896073731713293672365701795076660385681657862850000000 : ℝ) * G6 t + (745757121344430052392120806286836405233295827870261875000000000000 : ℝ) * G8 t + (299535084620366902543959123017362747489096700000000000000000000000 : ℝ) * G10 t + (230040016588691448046196786102481817500000000000000000000000000000 : ℝ) * G12 t + (55735864427566886712061276000000000000000000000000000000000000000 : ℝ) * G14 t + (33876297400434178462500000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 17524723011 := by
  apply spherical_bound u hu Fcap20 9885201541404668752164544037658923193555657148127872254296023818 17524723011 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (359735596121910941029803836812500000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (169358041106832921708454376683228808938294431798285232143607744959 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (934567601370962766154056321522580280677775339944005892752161721141 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2802691336081896073731713293672365701795076660385681657862850000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (745757121344430052392120806286836405233295827870261875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (299535084620366902543959123017362747489096700000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (230040016588691448046196786102481817500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (55735864427566886712061276000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (33876297400434178462500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (899697257003865673915334443125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * t^2 * (t^2 - ((1450123 : ℝ) / 100000000))^2 * (t^2 - ((5868219 : ℝ) / 100000000))^2 * (t^2 - ((337869 : ℝ) / 2500000))^2
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (24544176879097280184701560258947451241906042216564949492808698 : ℝ) + (422001711840863154477224002777663165033262091055914055261245399 : ℝ) * G2 t + (2330599956806127301767537238672435365263740394248437087873436701 : ℝ) * G4 t + (6992864194460873143224479460250380280849568403454019232105000000 : ℝ) * G6 t + (1861530865852545388250916880054270739140974794006418750000000000 : ℝ) * G8 t + (748016045022523226337693649244249458076649500000000000000000000 : ℝ) * G10 t + (574732476682278077462047298706952575000000000000000000000000000 : ℝ) * G12 t + (139319425957646987454958465000000000000000000000000000000000000 : ℝ) * G14 t + (84724481472467279625000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 17644319387 := by
  apply spherical_bound u hu Fcap21 24544176879097280184701560258947451241906042216564949492808698 17644319387 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (899697257003865673915334443125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (422001711840863154477224002777663165033262091055914055261245399 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2330599956806127301767537238672435365263740394248437087873436701 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (6992864194460873143224479460250380280849568403454019232105000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1861530865852545388250916880054270739140974794006418750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (748016045022523226337693649244249458076649500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (574732476682278077462047298706952575000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (139319425957646987454958465000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (84724481472467279625000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (225013898762375912351894091445312500000000000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * t^2 * (t^2 - ((181337 : ℝ) / 12500000))^2 * (t^2 - ((1468141 : ℝ) / 25000000))^2 * (t^2 - ((2704019 : ℝ) / 20000000))^2
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (6094462799478610048778922603685683898026408288176437422583962 : ℝ) + (105169898400653222877345559222553214266854890430325459996914431 : ℝ) * G2 t + (581353084332012581677920340235472897080940792785333004809330469 : ℝ) * G4 t + (1745299955455410624635011135495508194247667237586240232235000000 : ℝ) * G6 t + (464813406443641629607224856134205516080579052063293750000000000 : ℝ) * G8 t + (186850080992756578650969675457881124026654687500000000000000000 : ℝ) * G10 t + (143620891096001024611160824447557991406250000000000000000000000 : ℝ) * G12 t + (34828789373778185796775466406250000000000000000000000000000000 : ℝ) * G14 t + (21189556540638240726562500000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 17765374036 := by
  apply spherical_bound u hu Fcap22 6094462799478610048778922603685683898026408288176437422583962 17765374036 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (225013898762375912351894091445312500000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (105169898400653222877345559222553214266854890430325459996914431 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (581353084332012581677920340235472897080940792785333004809330469 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1745299955455410624635011135495508194247667237586240232235000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (464813406443641629607224856134205516080579052063293750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (186850080992756578650969675457881124026654687500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (143620891096001024611160824447557991406250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34828789373778185796775466406250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (21189556540638240726562500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (22510350111042281976280884000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * t^2 * (t^2 - ((1452277 : ℝ) / 100000000))^2 * (t^2 - ((5876911 : ℝ) / 100000000))^2 * (t^2 - ((3382127 : ℝ) / 25000000))^2
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (605238559543117664176655028588281243922189501239108701700030697 : ℝ) + (10482301044924231929998135097225050745169128908972848586709480361 : ℝ) * G2 t + (57990325155977706730359258995343365998042651974993782200209449664 : ℝ) * G4 t + (174184250935393483405334181777592496432817832127140042315200000000 : ℝ) * G6 t + (46409901255928418169120896241832208871229674222840000000000000000 : ℝ) * G8 t + (18664475907031950073222302235986813436313600000000000000000000000 : ℝ) * G10 t + (14352891481005439997717906862561120000000000000000000000000000000 : ℝ) * G12 t + (3482370263867477842498912000000000000000000000000000000000000000 : ℝ) * G14 t + (2119799439283562400000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 17887915560 := by
  apply spherical_bound u hu Fcap23 605238559543117664176655028588281243922189501239108701700030697 17887915560 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (22510350111042281976280884000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10482301044924231929998135097225050745169128908972848586709480361 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (57990325155977706730359258995343365998042651974993782200209449664 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (174184250935393483405334181777592496432817832127140042315200000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (46409901255928418169120896241832208871229674222840000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (18664475907031950073222302235986813436313600000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (14352891481005439997717906862561120000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (3482370263867477842498912000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2119799439283562400000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (2305977562061897120886557250000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((1453859 : ℝ) / 100000000))^2 * (t^2 - ((2940629 : ℝ) / 50000000))^2 * (t^2 - ((13536923 : ℝ) / 100000000))^2
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (61546222787492603987027672364091067806382726078795386719171738 : ℝ) + (1069843527921447864379970610010788002292786135180416478334781319 : ℝ) * G2 t + (5923390980869224700357087154736185810005677954555195532515609581 : ℝ) * G4 t + (17801113373134764725811328491155331698425757911526074440900000000 : ℝ) * G6 t + (4745065178897791961004575170646184936451240480867500000000000000 : ℝ) * G8 t + (1909140553864774132323328084388460082488200000000000000000000000 : ℝ) * G10 t + (1468793872860714403751929897700010000000000000000000000000000000 : ℝ) * G12 t + (356542480457873133107320000000000000000000000000000000000000000 : ℝ) * G14 t + (217153883389019850000000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 59 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 18011975456 := by
  apply spherical_bound u hu Fcap24 61546222787492603987027672364091067806382726078795386719171738 18011975456 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (2305977562061897120886557250000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1069843527921447864379970610010788002292786135180416478334781319 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (5923390980869224700357087154736185810005677954555195532515609581 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (17801113373134764725811328491155331698425757911526074440900000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4745065178897791961004575170646184936451240480867500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1909140553864774132323328084388460082488200000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1468793872860714403751929897700010000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (356542480457873133107320000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (217153883389019850000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap24]

end JointDZ.Dim59
