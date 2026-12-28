import Submission.BkzMath.JointDZ.Dim60Harmonic
open scoped BigOperators
namespace JointDZ.Dim60
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (70079219102126532870000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((1442077 : ℝ) / 100000000))^2 * (t^2 - ((2915769 : ℝ) / 50000000))^2 * (t^2 - ((3353673 : ℝ) / 25000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (1554917229084636247401911849647287500595636721496452025104 : ℝ) + (28136936432489762399133666717467107916265452248861570033759 : ℝ) * G2 t + (52515736095524248523577895715428810885042004357231393502885 : ℝ) * G4 t + (95414052168516675803666331905542768169683870133865812500000 : ℝ) * G6 t + (895740006674194184092398768988973768687088153125000000000000 : ℝ) * G8 t + (362385801760087949786021336830608716484375000000000000000000 : ℝ) * G10 t + (76421544307177881952203244673486328125000000000000000000000 : ℝ) * G12 t + (34615000551354916082019042968750000000000000000000000000000 : ℝ) * G14 t + (156869674851379394531250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 21825680321 := by
  apply spherical_bound u hu Fcap0 1554917229084636247401911849647287500595636721496452025104 21825680321 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (70079219102126532870000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (28136936432489762399133666717467107916265452248861570033759 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (52515736095524248523577895715428810885042004357231393502885 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (95414052168516675803666331905542768169683870133865812500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (895740006674194184092398768988973768687088153125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (362385801760087949786021336830608716484375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (76421544307177881952203244673486328125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34615000551354916082019042968750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (156869674851379394531250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (11217159677855797036800000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((288731 : ℝ) / 20000000))^2 * (t^2 - ((5835883 : ℝ) / 100000000))^2 * (t^2 - ((6710027 : ℝ) / 50000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (246943191611785169644760023843872657254804510806951535664 : ℝ) + (4487171577205001967659685717813954341928589281410163438519 : ℝ) * G2 t + (8382856785980849346292252568879678421900054267592445634285 : ℝ) * G4 t + (15239300207678919269845760243981997195081533706434825000000 : ℝ) * G6 t + (143130908221352215721262173641074809544381290500000000000000 : ℝ) * G8 t + (57929823197738323319405079233923759050000000000000000000000 : ℝ) * G10 t + (12221461471884157644477957569812500000000000000000000000000 : ℝ) * G12 t + (5538036648671194948312500000000000000000000000000000000000 : ℝ) * G14 t + (25109186631445312500000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 21989025382 := by
  apply spherical_bound u hu Fcap1 246943191611785169644760023843872657254804510806951535664 21989025382 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (11217159677855797036800000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4487171577205001967659685717813954341928589281410163438519 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8382856785980849346292252568879678421900054267592445634285 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (15239300207678919269845760243981997195081533706434825000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (143130908221352215721262173641074809544381290500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (57929823197738323319405079233923759050000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (12221461471884157644477957569812500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (5538036648671194948312500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (25109186631445312500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (3740548398675551777600000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((722617 : ℝ) / 50000000))^2 * (t^2 - ((5840229 : ℝ) / 100000000))^2 * (t^2 - ((1342847 : ℝ) / 10000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (81694981645926193411227687585081172801595239181100112592 : ℝ) + (1490641626757837022636705302575024807598357164581770288157 : ℝ) * G2 t + (2787157816080745104889235117877607122320065261405473391855 : ℝ) * G4 t + (5069495092433475687651860660800114284420994571763150000000 : ℝ) * G6 t + (47635486774819356932050321931969199289941539000000000000000 : ℝ) * G8 t + (19288276941501961456326534162071022700000000000000000000000 : ℝ) * G10 t + (4071149225649962722283937204054687500000000000000000000000 : ℝ) * G12 t + (1845729206991165017818359375000000000000000000000000000000 : ℝ) * G14 t + (8373075764599609375000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 22154588983 := by
  apply spherical_bound u hu Fcap2 81694981645926193411227687585081172801595239181100112592 22154588983 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (3740548398675551777600000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1490641626757837022636705302575024807598357164581770288157 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2787157816080745104889235117877607122320065261405473391855 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (5069495092433475687651860660800114284420994571763150000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (47635486774819356932050321931969199289941539000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (19288276941501961456326534162071022700000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4071149225649962722283937204054687500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1845729206991165017818359375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (8373075764599609375000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (4385207660489382870000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((1445811 : ℝ) / 100000000))^2 * (t^2 - ((5844577 : ℝ) / 100000000))^2 * (t^2 - ((1679611 : ℝ) / 12500000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (95013461737282838812599191614472757332225166265902573856 : ℝ) + (1740963464015244410216556701191609385679270342364698441151 : ℝ) * G2 t + (3258043055285176733943428441043903380593283335572150705765 : ℝ) * G4 t + (5929128602619398841982918123176114062550860497373531250000 : ℝ) * G6 t + (55738312695652268155774271164010810393071497656250000000000 : ℝ) * G8 t + (22579215129472349631910691682963948281250000000000000000000 : ℝ) * G10 t + (4767949379401157118764450664746093750000000000000000000000 : ℝ) * G12 t + (2162693324130441585107421875000000000000000000000000000000 : ℝ) * G14 t + (9816121079406738281250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 22322419742 := by
  apply spherical_bound u hu Fcap3 95013461737282838812599191614472757332225166265902573856 22322419742 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (4385207660489382870000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1740963464015244410216556701191609385679270342364698441151 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3258043055285176733943428441043903380593283335572150705765 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (5929128602619398841982918123176114062550860497373531250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (55738312695652268155774271164010810393071497656250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (22579215129472349631910691682963948281250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4767949379401157118764450664746093750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2162693324130441585107421875000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (9816121079406738281250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (718759611029394654720000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((1447391 : ℝ) / 100000000))^2 * (t^2 - ((2924463 : ℝ) / 50000000))^2 * (t^2 - ((53769 : ℝ) / 400000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (15449526324399654337422924382701894616614713368245616 : ℝ) + (284301910007787356427978179201289573743013757243201111 : ℝ) * G2 t + (532545781259815141287165351895654823638433041514985165 : ℝ) * G4 t + (969710345973794982556860131370868128867307376134000000 : ℝ) * G6 t + (9120195553535356179200903780998101932547636800000000000 : ℝ) * G8 t + (3696059671648623913732676730099879360000000000000000000 : ℝ) * G10 t + (780797210388756739492146478662500000000000000000000000 : ℝ) * G12 t + (354312051898608023309375000000000000000000000000000000 : ℝ) * G14 t + (1608916136953125000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 22492566060 := by
  apply spherical_bound u hu Fcap4 15449526324399654337422924382701894616614713368245616 22492566060 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (718759611029394654720000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (284301910007787356427978179201289573743013757243201111 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (532545781259815141287165351895654823638433041514985165 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (969710345973794982556860131370868128867307376134000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (9120195553535356179200903780998101932547636800000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3696059671648623913732676730099879360000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (780797210388756739492146478662500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (354312051898608023309375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1608916136953125000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (32915352921301960931250000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((45249 : ℝ) / 3125000))^2 * (t^2 - ((5853277 : ℝ) / 100000000))^2 * (t^2 - ((1345067 : ℝ) / 10000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (701817758842091743025376507660082982030021015572172748 : ℝ) + (12970377330789171508679717987428667529081895689638422233 : ℝ) * G2 t + (24317042478785664817670000780112146569147896225988228995 : ℝ) * G4 t + (44302396791310034729315581147823120010437599910154687500 : ℝ) * G6 t + (416856512850565135714447749173982325702343060546875000000 : ℝ) * G8 t + (169010523955809331034998352568052168212890625000000000000 : ℝ) * G10 t + (35720076140852132993061408930267333984375000000000000000 : ℝ) * G12 t + (16217077122206495157508850097656250000000000000000000000 : ℝ) * G14 t + (73679769502830505371093750000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 22665069903 := by
  apply spherical_bound u hu Fcap5 701817758842091743025376507660082982030021015572172748 22665069903 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (32915352921301960931250000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (12970377330789171508679717987428667529081895689638422233 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (24317042478785664817670000780112146569147896225988228995 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (44302396791310034729315581147823120010437599910154687500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (416856512850565135714447749173982325702343060546875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (169010523955809331034998352568052168212890625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (35720076140852132993061408930267333984375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (16217077122206495157508850097656250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (73679769502830505371093750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (112395962352631537008000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * t^2 * (t^2 - ((28991 : ℝ) / 2000000))^2 * (t^2 - ((5855609 : ℝ) / 100000000))^2 * (t^2 - ((3364773 : ℝ) / 25000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (2377167817445256835206522085512479658658388568048695824 : ℝ) + (44124254885190359756155118974820577676977787843539364879 : ℝ) * G2 t + (82799817049640652632462154624244866282053035776384389685 : ℝ) * G4 t + (150932124460592629010797986648574039316768222610732500000 : ℝ) * G6 t + (1420813241777268555382968063302348855631001405000000000000 : ℝ) * G8 t + (576306566771077888702892752333546511625000000000000000000 : ℝ) * G10 t + (121855786338458354202734424200703125000000000000000000000 : ℝ) * G12 t + (55348910230643196672324218750000000000000000000000000000 : ℝ) * G14 t + (251594100145019531250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 22839989719 := by
  apply spherical_bound u hu Fcap6 2377167817445256835206522085512479658658388568048695824 22839989719 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (112395962352631537008000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (44124254885190359756155118974820577676977787843539364879 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (82799817049640652632462154624244866282053035776384389685 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (150932124460592629010797986648574039316768222610732500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1420813241777268555382968063302348855631001405000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (576306566771077888702892752333546511625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (121855786338458354202734424200703125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (55348910230643196672324218750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (251594100145019531250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (274513824138441030000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * t^2 * (t^2 - ((1450127 : ℝ) / 100000000))^2 * (t^2 - ((2929981 : ℝ) / 50000000))^2 * (t^2 - ((3366113 : ℝ) / 25000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (5759126011666343006039527570172837023572947053999235286 : ℝ) + (107373345193332270631468200656214999937297260734160755181 : ℝ) * G2 t + (201683874093286090805939010879484232888232989665366339965 : ℝ) * G4 t + (367854485727853204280715002083590879851185556063187500000 : ℝ) * G6 t + (3464419272498745752553231994748056754129953125000000000000 : ℝ) * G8 t + (1405805165016526987082185000613832421875000000000000000000 : ℝ) * G10 t + (297365685843222769938682341064453125000000000000000000000 : ℝ) * G12 t + (135123931428367727453613281250000000000000000000000000000 : ℝ) * G14 t + (614488786926269531250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 23017372775 := by
  apply spherical_bound u hu Fcap7 5759126011666343006039527570172837023572947053999235286 23017372775 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (274513824138441030000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (107373345193332270631468200656214999937297260734160755181 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (201683874093286090805939010879484232888232989665366339965 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (367854485727853204280715002083590879851185556063187500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3464419272498745752553231994748056754129953125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1405805165016526987082185000613832421875000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (297365685843222769938682341064453125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (135123931428367727453613281250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (614488786926269531250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (527277053194370718525000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * t^2 * (t^2 - ((145171 : ℝ) / 10000000))^2 * (t^2 - ((1466079 : ℝ) / 25000000))^2 * (t^2 - ((3368219 : ℝ) / 25000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (10971185896424454025055090827909942384012362669690355152 : ℝ) + (205451351278510238437606110466832104724248725286894714917 : ℝ) * G2 t + (386241278543630512742099881869255046727535665635401453255 : ℝ) * G4 t + (704847422248106364068590971760664852253924076857800000000 : ℝ) * G6 t + (6641215052618145265054246911465130899052249750000000000000 : ℝ) * G8 t + (2696104204341790985371910426343842840625000000000000000000 : ℝ) * G10 t + (570565478021210212401438625249511718750000000000000000000 : ℝ) * G12 t + (259397514009339452323059082031250000000000000000000000000 : ℝ) * G14 t + (1180289691451263427734375000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 23197268688 := by
  apply spherical_bound u hu Fcap8 10971185896424454025055090827909942384012362669690355152 23197268688 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (527277053194370718525000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (205451351278510238437606110466832104724248725286894714917 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (386241278543630512742099881869255046727535665635401453255 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (704847422248106364068590971760664852253924076857800000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6641215052618145265054246911465130899052249750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2696104204341790985371910426343842840625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (570565478021210212401438625249511718750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (259397514009339452323059082031250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1180289691451263427734375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (1341470352360158672332763671875000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((5673 : ℝ) / 390625))^2 * (t^2 - ((45849 : ℝ) / 781250))^2 * (t^2 - ((13481301 : ℝ) / 100000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (27682491532495937839979102452780185599024585159162 : ℝ) + (520717350468728961748614835780649511466176535627127 : ℝ) * G2 t + (979799092720108543376705963070457467666730422291405 : ℝ) * G4 t + (1788981198878267159933071629631942010045748488281250 : ℝ) * G6 t + (16863814369386232306635271742841101649304199218750000 : ℝ) * G8 t + (6849163590629812456661228067619539499282836914062500 : ℝ) * G10 t + (1450126904639417611978674831707030534744262695312500 : ℝ) * G12 t + (659597916471458144881762564182281494140625000000000 : ℝ) * G14 t + (3002830520854331552982330322265625000000000000000 : ℝ) * G16 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 23379742513 := by
  apply spherical_bound u hu Fcap9 27682491532495937839979102452780185599024585159162 23379742513 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (1341470352360158672332763671875000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (520717350468728961748614835780649511466176535627127 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (979799092720108543376705963070457467666730422291405 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1788981198878267159933071629631942010045748488281250 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (16863814369386232306635271742841101649304199218750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (6849163590629812456661228067619539499282836914062500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1450126904639417611978674831707030534744262695312500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (659597916471458144881762564182281494140625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (3002830520854331552982330322265625000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (52769820098365107952500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * t^2 * (t^2 - ((90867 : ℝ) / 6250000))^2 * (t^2 - ((5873029 : ℝ) / 100000000))^2 * (t^2 - ((13486661 : ℝ) / 100000000))^2
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (1079988323447792752341333695772157967236799492915406126408 : ℝ) + (20407586887984496207852557817166632143048975527714516312093 : ℝ) * G2 t + (38436474731941539105653336374127987148858548956479885686895 : ℝ) * G4 t + (70220717496071263428314288636256128967688492252865609375000 : ℝ) * G6 t + (662239830667191059663320915556857020282522740429687500000000 : ℝ) * G8 t + (269077433475643374693871246321151837050781250000000000000000 : ℝ) * G10 t + (56993139690142080838816912566137695312500000000000000000000 : ℝ) * G12 t + (25934664501438327172430419921875000000000000000000000000000 : ℝ) * G14 t + (118123241480941772460937500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 23564841910 := by
  apply spherical_bound u hu Fcap10 1079988323447792752341333695772157967236799492915406126408 23564841910 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (52769820098365107952500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (20407586887984496207852557817166632143048975527714516312093 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (38436474731941539105653336374127987148858548956479885686895 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (70220717496071263428314288636256128967688492252865609375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (662239830667191059663320915556857020282522740429687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (269077433475643374693871246321151837050781250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (56993139690142080838816912566137695312500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (25934664501438327172430419921875000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (118123241480941772460937500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (109981007900909895750000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * t^2 * (t^2 - ((29089 : ℝ) / 2000000))^2 * (t^2 - ((2937681 : ℝ) / 50000000))^2 * (t^2 - ((843443 : ℝ) / 6250000))^2
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (2232209367670579835348822283363090691946654591960184 : ℝ) + (42374196987917481879435694789423971854588324912789439 : ℝ) * G2 t + (79884485606682357305734470546630188843667029703818085 : ℝ) * G4 t + (146023221028602681018208782518577066703873196258125000 : ℝ) * G6 t + (1377742012637018840312526400098902913776006562500000000 : ℝ) * G8 t + (560038314090349864390543571422266796875000000000000000 : ℝ) * G10 t + (118673528005498275835372021318359375000000000000000000 : ℝ) * G12 t + (54026768998841612457275390625000000000000000000000000 : ℝ) * G14 t + (246188316169738769531250000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 23752627094 := by
  apply spherical_bound u hu Fcap11 2232209367670579835348822283363090691946654591960184 23752627094 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (109981007900909895750000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (42374196987917481879435694789423971854588324912789439 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (79884485606682357305734470546630188843667029703818085 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (146023221028602681018208782518577066703873196258125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1377742012637018840312526400098902913776006562500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (560038314090349864390543571422266796875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (118673528005498275835372021318359375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (54026768998841612457275390625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (246188316169738769531250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (13866522700033349913600000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * t^2 * (t^2 - ((291207 : ℝ) / 20000000))^2 * (t^2 - ((5879721 : ℝ) / 100000000))^2 * (t^2 - ((13503517 : ℝ) / 100000000))^2
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (279073307417138279267751438566644856576108919116130075952 : ℝ) + (5322090301037721140244665640777272735494491225381350060467 : ℝ) * G2 t + (10042049542206327168778721038901418213065355615482656661505 : ℝ) * G4 t + (18365988582911864518380469270984289985366426108036550000000 : ℝ) * G6 t + (173363902225305341739565697723960485366554446000000000000000 : ℝ) * G8 t + (70502287179903546887895844184385887400000000000000000000000 : ℝ) * G10 t + (14946610519546672424614425660875000000000000000000000000000 : ℝ) * G12 t + (6807962667680069777281250000000000000000000000000000000000 : ℝ) * G14 t + (31039685303906250000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 23943159355 := by
  apply spherical_bound u hu Fcap12 279073307417138279267751438566644856576108919116130075952 23943159355 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (13866522700033349913600000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5322090301037721140244665640777272735494491225381350060467 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (10042049542206327168778721038901418213065355615482656661505 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (18365988582911864518380469270984289985366426108036550000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (173363902225305341739565697723960485366554446000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (70502287179903546887895844184385887400000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (14946610519546672424614425660875000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (6807962667680069777281250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (31039685303906250000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (211332095159181127560000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * t^2 * (t^2 - ((1456613 : ℝ) / 100000000))^2 * (t^2 - ((5884081 : ℝ) / 100000000))^2 * (t^2 - ((3377219 : ℝ) / 25000000))^2
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (4217610133131529522488993488957676458726713620311546158512 : ℝ) + (80811595852993389938708557954846117325608191601305481908477 : ℝ) * G2 t + (152631398213825156416892180885801234914381201780934124416655 : ℝ) * G4 t + (279312504850882071587529625174406528181454179847361687500000 : ℝ) * G6 t + (2637756311511398346716024133175005251093508771875000000000000 : ℝ) * G8 t + (1073143468327473005233118153064178249687500000000000000000000 : ℝ) * G10 t + (227599229124761749243350318631640625000000000000000000000000 : ℝ) * G12 t + (103710841659380642520996093750000000000000000000000000000000 : ℝ) * G14 t + (473058882191162109375000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 24136495534 := by
  apply spherical_bound u hu Fcap13 4217610133131529522488993488957676458726713620311546158512 24136495534 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (211332095159181127560000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (80811595852993389938708557954846117325608191601305481908477 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (152631398213825156416892180885801234914381201780934124416655 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (279312504850882071587529625174406528181454179847361687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2637756311511398346716024133175005251093508771875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1073143468327473005233118153064178249687500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (227599229124761749243350318631640625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (103710841659380642520996093750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (473058882191162109375000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (13530649623829035984000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((7291 : ℝ) / 500000))^2 * (t^2 - ((5888443 : ℝ) / 100000000))^2 * (t^2 - ((13517307 : ℝ) / 100000000))^2
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (267735954565297293781531363693491580702093236687934848 : ℝ) + (5154116053696521277772637502280614475154116636636841333 : ℝ) * G2 t + (9743290485398045572145316797621534437390118995905885495 : ℝ) * G4 t + (17839599738495933870133728932830629751844642467553750000 : ℝ) * G6 t + (168549698056089205092680207755022633966504878750000000000 : ℝ) * G8 t + (68603444621580400809190891622913571875000000000000000000 : ℝ) * G10 t + (14556684360909521812765541365781250000000000000000000000 : ℝ) * G12 t + (6636442606727712149414062500000000000000000000000000000 : ℝ) * G14 t + (30287846157714843750000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 24332703815 := by
  apply spherical_bound u hu Fcap14 267735954565297293781531363693491580702093236687934848 24332703815 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (13530649623829035984000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5154116053696521277772637502280614475154116636636841333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (9743290485398045572145316797621534437390118995905885495 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (17839599738495933870133728932830629751844642467553750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (168549698056089205092680207755022633966504878750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (68603444621580400809190891622913571875000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (14556684360909521812765541365781250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (6636442606727712149414062500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (30287846157714843750000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (2115007223977632441600000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * t^2 * (t^2 - ((729389 : ℝ) / 50000000))^2 * (t^2 - ((5890777 : ℝ) / 100000000))^2 * (t^2 - ((2704533 : ℝ) / 20000000))^2
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (41497471149432912707445540129545801360802447401350720248 : ℝ) + (802725085959061478586828138623250168629116788057298169733 : ℝ) * G2 t + (1519053027769044878972713556599296325724666149010190816495 : ℝ) * G4 t + (2782996848479033925898969371780010758335219121274925000000 : ℝ) * G6 t + (26305948882031057086428775534291777431770411500000000000000 : ℝ) * G8 t + (10711389297908095982019050702252802750000000000000000000000 : ℝ) * G10 t + (2273667605985692502198019578187500000000000000000000000000 : ℝ) * G12 t + (1036961982019421560781250000000000000000000000000000000000 : ℝ) * G14 t + (4734363478710937500000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 24531852524 := by
  apply spherical_bound u hu Fcap15 41497471149432912707445540129545801360802447401350720248 24531852524 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (2115007223977632441600000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (802725085959061478586828138623250168629116788057298169733 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1519053027769044878972713556599296325724666149010190816495 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2782996848479033925898969371780010758335219121274925000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (26305948882031057086428775534291777431770411500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10711389297908095982019050702252802750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2273667605985692502198019578187500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1036961982019421560781250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4734363478710937500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (3385360979767756772640000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * t^2 * (t^2 - ((730183 : ℝ) / 50000000))^2 * (t^2 - ((5895141 : ℝ) / 100000000))^2 * (t^2 - ((13531097 : ℝ) / 100000000))^2
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (65849737434798759760584309187889750831945465120750398030608 : ℝ) + (1279922284341904057340636581023646856055392170121750294785293 : ℝ) * G2 t + (2424226622430092406499073080825324210730274664739365590584895 : ℝ) * G4 t + (4443717937063125090787569989908212948157195715343419375000000 : ℝ) * G6 t + (42022948846678011751826134321406751892568601287500000000000000 : ℝ) * G8 t + (17118799890703097664809909808154571726250000000000000000000000 : ℝ) * G10 t + (3635449902354024977948726984723437500000000000000000000000000 : ℝ) * G12 t + (1658875165622735967897656250000000000000000000000000000000000 : ℝ) * G14 t + (7578002194584960937500000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 24733993592 := by
  apply spherical_bound u hu Fcap16 65849737434798759760584309187889750831945465120750398030608 24733993592 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (3385360979767756772640000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1279922284341904057340636581023646856055392170121750294785293 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2424226622430092406499073080825324210730274664739365590584895 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4443717937063125090787569989908212948157195715343419375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (42022948846678011751826134321406751892568601287500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (17118799890703097664809909808154571726250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (3635449902354024977948726984723437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1658875165622735967897656250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (7578002194584960937500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (206708414927239599257812500000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * t^2 * (t^2 - ((91309 : ℝ) / 6250000))^2 * (t^2 - ((2949753 : ℝ) / 50000000))^2 * (t^2 - ((3384883 : ℝ) / 25000000))^2
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (3985939526074046704220973743993409568694605437771616632 : ℝ) + (77852550560401870056115288867523060678270287296033494997 : ℝ) * G2 t + (147589964916142343803789937200881708102266123906425834455 : ℝ) * G4 t + (270685113941043730040045752992779048607202311409703125000 : ℝ) * G6 t + (2560959984117567922985861351370106642397382617187500000000 : ℝ) * G8 t + (1043716902372621054174743898319614572753906250000000000000 : ℝ) * G10 t + (221752136443280213697387411000823974609375000000000000000 : ℝ) * G12 t + (101236492889942995910739898681640625000000000000000000000 : ℝ) * G14 t + (462708949302434921264648437500000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 24939216272 := by
  apply spherical_bound u hu Fcap17 3985939526074046704220973743993409568694605437771616632 24939216272 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (206708414927239599257812500000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (77852550560401870056115288867523060678270287296033494997 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (147589964916142343803789937200881708102266123906425834455 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (270685113941043730040045752992779048607202311409703125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2560959984117567922985861351370106642397382617187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1043716902372621054174743898319614572753906250000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (221752136443280213697387411000823974609375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (101236492889942995910739898681640625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (462708949302434921264648437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (413581619819900191816406250000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * t^2 * (t^2 - ((731267 : ℝ) / 50000000))^2 * (t^2 - ((23062 : ℝ) / 390625))^2 * (t^2 - ((13544889 : ℝ) / 100000000))^2
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (7905957555469526585869597815802664419891296836068856091 : ℝ) + (155183303894052718351371745743226751014311849936570072336 : ℝ) * G2 t + (294479846005404817191483529764508462696894957529603921040 : ℝ) * G4 t + (540404292711136006538335718299059248985325235723833984375 : ℝ) * G6 t + (5115149626746194358906368991093827045938906781005859375000 : ℝ) * G8 t + (2085542914000795435756206540855226539459228515625000000000 : ℝ) * G10 t + (443283458023392610126413169171428680419921875000000000000 : ℝ) * G12 t + (202458554963342558392167091369628906250000000000000000000 : ℝ) * G14 t + (925786774694323539733886718750000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 25147576177 := by
  apply spherical_bound u hu Fcap18 7905957555469526585869597815802664419891296836068856091 25147576177 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (413581619819900191816406250000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (155183303894052718351371745743226751014311849936570072336 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (294479846005404817191483529764508462696894957529603921040 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (540404292711136006538335718299059248985325235723833984375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5115149626746194358906368991093827045938906781005859375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (2085542914000795435756206540855226539459228515625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (443283458023392610126413169171428680419921875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (202458554963342558392167091369628906250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (925786774694323539733886718750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (282450904829828592000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((182889 : ℝ) / 12500000))^2 * (t^2 - ((5906207 : ℝ) / 100000000))^2 * (t^2 - ((542133 : ℝ) / 4000000))^2
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (5352150527837079490150469654460877054781517912341824 : ℝ) + (105581680847234412643933645439007313292249884328815879 : ℝ) * G2 t + (200547995597024347819611065067096103470148063845074685 : ℝ) * G4 t + (368232011687086610152602607024647687415222415023750000 : ℝ) * G6 t + (3487047449672316122072618636842036812903136250000000000 : ℝ) * G8 t + (1422351953611593218297680806055596750000000000000000000 : ℝ) * G10 t + (302455081503708561398887436093750000000000000000000000 : ℝ) * G12 t + (138201675069604320078125000000000000000000000000000000 : ℝ) * G14 t + (632255641113281250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 25359155943 := by
  apply spherical_bound u hu Fcap19 5352150527837079490150469654460877054781517912341824 25359155943 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (282450904829828592000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (105581680847234412643933645439007313292249884328815879 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (200547995597024347819611065067096103470148063845074685 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (368232011687086610152602607024647687415222415023750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3487047449672316122072618636842036812903136250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1422351953611593218297680806055596750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (302455081503708561398887436093750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (138201675069604320078125000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (632255641113281250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (52980646177310246752500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * t^2 * (t^2 - ((1464703 : ℝ) / 100000000))^2 * (t^2 - ((369411 : ℝ) / 6250000))^2 * (t^2 - ((13558681 : ℝ) / 100000000))^2
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (995112688697692798540990920635456970112830229554283648968 : ℝ) + (19730027864426527282956630348331170203123225784111390293853 : ℝ) * G2 t + (37513417982987933915265587846821710716486927130596301173295 : ℝ) * G4 t + (68920155025944930093587397430607233011871076503383859375000 : ℝ) * G6 t + (652956120846408089279068663294630743564779996679687500000000 : ℝ) * G8 t + (266449088880173428779116602805515538203125000000000000000000 : ℝ) * G10 t + (56682039433915086067322274179516601562500000000000000000000 : ℝ) * G12 t + (25910950874240986301147460937500000000000000000000000000000 : ℝ) * G14 t + (118595167665023803710937500000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 25574027672 := by
  apply spherical_bound u hu Fcap20 995112688697692798540990920635456970112830229554283648968 25574027672 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (52980646177310246752500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (19730027864426527282956630348331170203123225784111390293853 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (37513417982987933915265587846821710716486927130596301173295 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (68920155025944930093587397430607233011871076503383859375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (652956120846408089279068663294630743564779996679687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (266449088880173428779116602805515538203125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (56682039433915086067322274179516601562500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (25910950874240986301147460937500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (118595167665023803710937500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (45228161623124805811200000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * t^2 * (t^2 - ((1465281 : ℝ) / 100000000))^2 * (t^2 - ((1182989 : ℝ) / 20000000))^2 * (t^2 - ((13567119 : ℝ) / 100000000))^2
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (841948424352217481872648530571282191135703271535713634544 : ℝ) + (16778295419915231507923454595035558454271698156297055573999 : ℝ) * G2 t + (31930513855996253497880087641165707948173139295083030646485 : ℝ) * G4 t + (58694964498231061859216485723177814644438484200097550000000 : ℝ) * G6 t + (556336287463476971216301036054676064640808998000000000000000 : ℝ) * G8 t + (227122955566822524877006203947981613000000000000000000000000 : ℝ) * G10 t + (48338456870083110581811754322375000000000000000000000000000 : ℝ) * G12 t + (22107761205140865355156250000000000000000000000000000000000 : ℝ) * G14 t + (101241524932031250000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 25792268912 := by
  apply spherical_bound u hu Fcap21 841948424352217481872648530571282191135703271535713634544 25792268912 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (45228161623124805811200000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (16778295419915231507923454595035558454271698156297055573999 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (31930513855996253497880087641165707948173139295083030646485 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (58694964498231061859216485723177814644438484200097550000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (556336287463476971216301036054676064640808998000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (227122955566822524877006203947981613000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (48338456870083110581811754322375000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (22107761205140865355156250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (101241524932031250000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (848365789279364258760000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * t^2 * (t^2 - ((1466873 : ℝ) / 100000000))^2 * (t^2 - ((36983 : ℝ) / 625000))^2 * (t^2 - ((542899 : ℝ) / 4000000))^2
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (15652920430790522901697404953417508491563795954591188 : ℝ) + (313553651505441690772130035285508656896407520115276473 : ℝ) * G2 t + (597343960628538828916156168622319705718262831704082595 : ℝ) * G4 t + (1098706816472614890589838534244712517838112813565312500 : ℝ) * G6 t + (10418814189162045335871171411443752036065619296875000000 : ℝ) * G8 t + (4255183523436122451276073038007805596875000000000000000 : ℝ) * G10 t + (905980025193850336606132937342578125000000000000000000 : ℝ) * G12 t + (414514828872038613445898437500000000000000000000000000 : ℝ) * G14 t + (1899034652845458984375000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 26013970060 := by
  apply spherical_bound u hu Fcap22 15652920430790522901697404953417508491563795954591188 26013970060 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (848365789279364258760000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (313553651505441690772130035285508656896407520115276473 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (597343960628538828916156168622319705718262831704082595 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1098706816472614890589838534244712517838112813565312500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (10418814189162045335871171411443752036065619296875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4255183523436122451276073038007805596875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (905980025193850336606132937342578125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (414514828872038613445898437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1899034652845458984375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (1381353540648252600000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * t^2 * (t^2 - ((366863 : ℝ) / 25000000))^2 * (t^2 - ((1480413 : ℝ) / 25000000))^2 * (t^2 - ((2716183 : ℝ) / 20000000))^2
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (25257195949426782207783569569915703786752407517974843 : ℝ) + (508578562826467048285997079698709728653881743490865353 : ℝ) * G2 t + (969777819091969024030285515805609266598287243532630170 : ℝ) * G4 t + (1784700949207669198938132215321658874917846478925000000 : ℝ) * G6 t + (16931714292910956083227322349342593412161500000000000000 : ℝ) * G8 t + (6918221758416368098639385793119423437500000000000000000 : ℝ) * G10 t + (1473653847690587099232218176757812500000000000000000000 : ℝ) * G12 t + (674576537437094515869140625000000000000000000000000000 : ℝ) * G14 t + (3092107525634765625000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 26239192774 := by
  apply spherical_bound u hu Fcap23 25257195949426782207783569569915703786752407517974843 26239192774 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (1381353540648252600000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (508578562826467048285997079698709728653881743490865353 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (969777819091969024030285515805609266598287243532630170 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1784700949207669198938132215321658874917846478925000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (16931714292910956083227322349342593412161500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (6918221758416368098639385793119423437500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1473653847690587099232218176757812500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (674576537437094515869140625000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (3092107525634765625000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (5842866296556432000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((734523 : ℝ) / 50000000))^2 * (t^2 - ((237041 : ℝ) / 4000000))^2 * (t^2 - ((3397339 : ℝ) / 25000000))^2
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (105861410682634166762868733905303112822602486585136 : ℝ) + (2142831815117358995063085547112813358586371865910281 : ℝ) * G2 t + (4089730634020573778151828623228965539077351163941715 : ℝ) * G4 t + (7530492536660713308825206038044793238804656822500000 : ℝ) * G6 t + (71475695724022048664098821859990704822555000000000000 : ℝ) * G8 t + (29217793712465294454042499747290375000000000000000000 : ℝ) * G10 t + (6226624646336571060872108046875000000000000000000000 : ℝ) * G12 t + (2851733333754218925781250000000000000000000000000000 : ℝ) * G14 t + (13079034667968750000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 60 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 26468050152 := by
  apply spherical_bound u hu Fcap24 105861410682634166762868733905303112822602486585136 26468050152 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (5842866296556432000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2142831815117358995063085547112813358586371865910281 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4089730634020573778151828623228965539077351163941715 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7530492536660713308825206038044793238804656822500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (71475695724022048664098821859990704822555000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (29217793712465294454042499747290375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6226624646336571060872108046875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2851733333754218925781250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (13079034667968750000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap24]

end JointDZ.Dim60
