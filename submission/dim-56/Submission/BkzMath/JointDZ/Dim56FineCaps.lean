import Submission.BkzMath.JointDZ.Dim56Harmonic
open scoped BigOperators
namespace JointDZ.Dim56
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (8284232375132587822265625000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((318529 : ℝ) / 25000000))^2 * (t^2 - ((5416513 : ℝ) / 100000000))^2 * (t^2 - ((406617 : ℝ) / 3125000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (656281799773853694516933466768555080251325230487558950 : ℝ) + (8492668859478487538307597158877402292562639806086164608 : ℝ) * G2 t + (42799552487393043953026682519518504748133078249588840033 : ℝ) * G4 t + (120153991972840907994233497591111619614831002870767578125 : ℝ) * G6 t + (6024572103059333784404709071747058743039790344238281250 : ℝ) * G8 t + (239573120420020623588648473039093958673477172851562500000 : ℝ) * G10 t + (173133718892340286302060079451560974121093750000000000000 : ℝ) * G12 t + (6637567388524030677464008331298828125000000000000000000 : ℝ) * G14 t + (1253040521774590015411376953125000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 6245672730 := by
  apply spherical_bound u hu Fcap0 656281799773853694516933466768555080251325230487558950 6245672730 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (8284232375132587822265625000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8492668859478487538307597158877402292562639806086164608 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (42799552487393043953026682519518504748133078249588840033 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (120153991972840907994233497591111619614831002870767578125 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6024572103059333784404709071747058743039790344238281250 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (239573120420020623588648473039093958673477172851562500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (173133718892340286302060079451560974121093750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (6637567388524030677464008331298828125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1253040521774590015411376953125000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (25873313519495365000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((319127 : ℝ) / 25000000))^2 * (t^2 - ((5424501 : ℝ) / 100000000))^2 * (t^2 - ((13022961 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (2039813232241595426208144675580307009108843241101099775 : ℝ) + (26428939787219112481470452817002126592080488294233613241 : ℝ) * G2 t + (133256337977202952854812458001712084712666271283937200966 : ℝ) * G4 t + (374254547067359171301703719376840374610492233652679687500 : ℝ) * G6 t + (18773306083716432975268259364189274821661181640625000000 : ℝ) * G8 t + (746889003834800744460051290456637009277343750000000000000 : ℝ) * G10 t + (540042488365526222299983750976562500000000000000000000000 : ℝ) * G12 t + (20716392529826140979003906250000000000000000000000000000 : ℝ) * G14 t + (3913496001129150390625000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 6272124106 := by
  apply spherical_bound u hu Fcap1 2039813232241595426208144675580307009108843241101099775 6272124106 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (25873313519495365000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (26428939787219112481470452817002126592080488294233613241 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (133256337977202952854812458001712084712666271283937200966 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (374254547067359171301703719376840374610492233652679687500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (18773306083716432975268259364189274821661181640625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (746889003834800744460051290456637009277343750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (540042488365526222299983750976562500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (20716392529826140979003906250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (3913496001129150390625000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (66326878086141635703125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((639923 : ℝ) / 50000000))^2 * (t^2 - ((2715277 : ℝ) / 50000000))^2 * (t^2 - ((1629273 : ℝ) / 12500000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (5203957502077200074341704547492099457962086658121458975 : ℝ) + (67510846147456905298224058312990020068164728216099609609 : ℝ) * G2 t + (340566652251542680625050111818952748237736172217700806884 : ℝ) * G4 t + (956892444570671856849911109383297795660160666890191406250 : ℝ) * G6 t + (48019860060223349955176793226515500363153186035156250000 : ℝ) * G8 t + (1911333607664350288888992065467828450927734375000000000000 : ℝ) * G10 t + (1382710501101002976828880417541503906250000000000000000000 : ℝ) * G12 t + (53072281322302796027984619140625000000000000000000000000 : ℝ) * G14 t + (10032343633215427398681640625000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 6298742709 := by
  apply spherical_bound u hu Fcap2 5203957502077200074341704547492099457962086658121458975 6298742709 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (66326878086141635703125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (67510846147456905298224058312990020068164728216099609609 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (340566652251542680625050111818952748237736172217700806884 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (956892444570671856849911109383297795660160666890191406250 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (48019860060223349955176793226515500363153186035156250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1911333607664350288888992065467828450927734375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1382710501101002976828880417541503906250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (53072281322302796027984619140625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (10032343633215427398681640625000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (1698646926806143776000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((128319 : ℝ) / 10000000))^2 * (t^2 - ((1087711 : ℝ) / 20000000))^2 * (t^2 - ((13042399 : ℝ) / 100000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (132636007098627051055037186928179937264564443028615725 : ℝ) + (1722939166253417906257129108403921393885554193146719879 : ℝ) * G2 t + (8696324923471131442620496606531484269898686646702479154 : ℝ) * G4 t + (24444914665639743882664098354076359958912501584084375000 : ℝ) * G6 t + (1227240706862582631184259500404407201928851562500000000 : ℝ) * G8 t + (48869237858599000450765191588883634921875000000000000000 : ℝ) * G10 t + (35370224648735428291186802743750000000000000000000000000 : ℝ) * G12 t + (1358341461323020120375000000000000000000000000000000000 : ℝ) * G14 t + (256930676868164062500000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 6325529341 := by
  apply spherical_bound u hu Fcap3 132636007098627051055037186928179937264564443028615725 6325529341 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (1698646926806143776000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1722939166253417906257129108403921393885554193146719879 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8696324923471131442620496606531484269898686646702479154 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24444914665639743882664098354076359958912501584084375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1227240706862582631184259500404407201928851562500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (48869237858599000450765191588883634921875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (35370224648735428291186802743750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1358341461323020120375000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (256930676868164062500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (1699325910281649650000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((1285593 : ℝ) / 100000000))^2 * (t^2 - ((1361641 : ℝ) / 25000000))^2 * (t^2 - ((1305363 : ℝ) / 10000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (132045424783262270807179230352914390936546247236264975 : ℝ) + (1717421510089994441513248773329389473513866513516362249 : ℝ) * G2 t + (8672734959006789612935084598428669001288090950003534774 : ℝ) * G4 t + (24388720416487318285028718764960169668598885918098437500 : ℝ) * G6 t + (1224943117056958876433670709340955450415330078125000000 : ℝ) * G8 t + (48800615816572362776560056757073902514648437500000000000 : ℝ) * G10 t + (35339157507721098210892711420898437500000000000000000000 : ℝ) * G12 t + (1357959672279895562243652343750000000000000000000000000 : ℝ) * G14 t + (257033377247619628906250000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 6352486138 := by
  apply spherical_bound u hu Fcap4 132045424783262270807179230352914390936546247236264975 6352486138 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (1699325910281649650000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1717421510089994441513248773329389473513866513516362249 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8672734959006789612935084598428669001288090950003534774 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24388720416487318285028718764960169668598885918098437500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1224943117056958876433670709340955450415330078125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (48800615816572362776560056757073902514648437500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (35339157507721098210892711420898437500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1357959672279895562243652343750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (257033377247619628906250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (10625031433948396850000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((644473 : ℝ) / 50000000))^2 * (t^2 - ((272729 : ℝ) / 5000000))^2 * (t^2 - ((13061851 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (821642684604651018257282374288322977263830039275578975 : ℝ) + (10700685403100592836534637343713552847183648368395332409 : ℝ) * G2 t + (54066499201296663518330665912879280574120640007905690934 : ℝ) * G4 t + (152108331696810597639191338515997718454819796288160937500 : ℝ) * G6 t + (7642992439955679316680863771180744880067908203125000000 : ℝ) * G8 t + (304623303956373021753041524081868340551757812500000000000 : ℝ) * G10 t + (220699677238545035168053909506835937500000000000000000000 : ℝ) * G12 t + (8485303655848434213879394531250000000000000000000000000 : ℝ) * G14 t + (1607100613429260253906250000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 6379615082 := by
  apply spherical_bound u hu Fcap5 821642684604651018257282374288322977263830039275578975 6379615082 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (10625031433948396850000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10700685403100592836534637343713552847183648368395332409 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (54066499201296663518330665912879280574120640007905690934 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (152108331696810597639191338515997718454819796288160937500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7642992439955679316680863771180744880067908203125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (304623303956373021753041524081868340551757812500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (220699677238545035168053909506835937500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (8485303655848434213879394531250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1607100613429260253906250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (27210948548102805024000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * t^2 * (t^2 - ((258271 : ℝ) / 20000000))^2 * (t^2 - ((5460653 : ℝ) / 100000000))^2 * (t^2 - ((1307309 : ℝ) / 10000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (2094086558840839777291799475837600541713724727461909975 : ℝ) + (27308432121459951940428084494730997322999467101686499649 : ℝ) * G2 t + (138050559872906526253932969269059584848937832629090214674 : ℝ) * G4 t + (388548243473277646524336568981135782816908769942365625000 : ℝ) * G6 t + (19531637546011491495170254205405189408014476562500000000 : ℝ) * G8 t + (778819507388772080508149283451962034531250000000000000000 : ℝ) * G10 t + (564540690348694378622089645993750000000000000000000000000 : ℝ) * G12 t + (21717318515626535018078125000000000000000000000000000000 : ℝ) * G14 t + (4115821433141601562500000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 6406917467 := by
  apply spherical_bound u hu Fcap6 2094086558840839777291799475837600541713724727461909975 6406917467 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (27210948548102805024000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (27308432121459951940428084494730997322999467101686499649 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (138050559872906526253932969269059584848937832629090214674 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (388548243473277646524336568981135782816908769942365625000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (19531637546011491495170254205405189408014476562500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (778819507388772080508149283451962034531250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (564540690348694378622089645993750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (21717318515626535018078125000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4115821433141601562500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (21267045934446188800000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * t^2 * (t^2 - ((1294717 : ℝ) / 100000000))^2 * (t^2 - ((2734341 : ℝ) / 50000000))^2 * (t^2 - ((2616263 : ℝ) / 20000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (1628756135167536056125484366260320854144599249916331325 : ℝ) + (21268642447594098792012170768638342702040094835782938253 : ℝ) * G2 t + (107576881273455485948964440163679570704241654238791606928 : ℝ) * G4 t + (302912791637792946805739688898050685357992096152925000000 : ℝ) * G6 t + (15233331687676208155233612771706584435761312500000000000 : ℝ) * G8 t + (607691932124353414121120960622981318750000000000000000000 : ℝ) * G10 t + (440706808225599245689981448750000000000000000000000000000 : ℝ) * G12 t + (16962741700140684628125000000000000000000000000000000000 : ℝ) * G14 t + (3216770018945312500000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 6434395632 := by
  apply spherical_bound u hu Fcap7 1628756135167536056125484366260320854144599249916331325 6434395632 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (21267045934446188800000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (21268642447594098792012170768638342702040094835782938253 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (107576881273455485948964440163679570704241654238791606928 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (302912791637792946805739688898050685357992096152925000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (15233331687676208155233612771706584435761312500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (607691932124353414121120960622981318750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (440706808225599245689981448750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (16962741700140684628125000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (3216770018945312500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (17020432009295528660000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * t^2 * (t^2 - ((648567 : ℝ) / 50000000))^2 * (t^2 - ((5476719 : ℝ) / 100000000))^2 * (t^2 - ((13092563 : ℝ) / 100000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (1297153809426445653876992880172427714955688776356992956975 : ℝ) + (16960295764739800159277301340445412260341781927768374983529 : ℝ) * G2 t + (85827477989107134749586907903895712093744927594898178901554 : ℝ) * G4 t + (241771512921588702032240664196271624129854735810674296875000 : ℝ) * G6 t + (12163767609788520042763693597491763127495865039062500000000 : ℝ) * G8 t + (485467813586121476416619648186906562880859375000000000000000 : ℝ) * G10 t + (352253893247777437382710062027343750000000000000000000000000 : ℝ) * G12 t + (13566331941311358083359375000000000000000000000000000000000 : ℝ) * G14 t + (2574443839815063476562500000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 6462050648 := by
  apply spherical_bound u hu Fcap8 1297153809426445653876992880172427714955688776356992956975 6462050648 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (17020432009295528660000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (16960295764739800159277301340445412260341781927768374983529 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (85827477989107134749586907903895712093744927594898178901554 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (241771512921588702032240664196271624129854735810674296875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (12163767609788520042763693597491763127495865039062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (485467813586121476416619648186906562880859375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (352253893247777437382710062027343750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (13566331941311358083359375000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2574443839815063476562500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (1702722862777998600000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((260101 : ℝ) / 20000000))^2 * (t^2 - ((2742381 : ℝ) / 50000000))^2 * (t^2 - ((6550397 : ℝ) / 50000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (129138118552035717323529215623993531930792877696314775 : ℝ) + (1690770541873745124263593032680198742818461702611172641 : ℝ) * G2 t + (8560824860117261649061087203371134974383060905902357866 : ℝ) * G4 t + (24126055616452279369560124695491458137957813955987500000 : ℝ) * G6 t + (1214319432477308973863448837175923282797140625000000000 : ℝ) * G8 t + (48485935742443367388261728909949536523437500000000000000 : ℝ) * G10 t + (35198097780759599036290667792968750000000000000000000000 : ℝ) * G12 t + (1356318004729477650244140625000000000000000000000000000 : ℝ) * G14 t + (257547186968994140625000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 6489885767 := by
  apply spherical_bound u hu Fcap9 129138118552035717323529215623993531930792877696314775 6489885767 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (1702722862777998600000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1690770541873745124263593032680198742818461702611172641 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8560824860117261649061087203371134974383060905902357866 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24126055616452279369560124695491458137957813955987500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1214319432477308973863448837175923282797140625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (48485935742443367388261728909949536523437500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (35198097780759599036290667792968750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1356318004729477650244140625000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (257547186968994140625000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (1663479160450226861328125000000000000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * t^2 * (t^2 - ((81433 : ℝ) / 6250000))^2 * (t^2 - ((686357 : ℝ) / 12500000))^2 * (t^2 - ((262241 : ℝ) / 2000000))^2
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (125547895512313340327966498691375789919374554124975 : ℝ) + (1645987670384754648473098143776509973893409726781749 : ℝ) * G2 t + (8338402320065120477203893606695154276201026021953649 : ℝ) * G4 t + (23509077154638207364752531383214704742862903935234375 : ℝ) * G6 t + (1183765039675288908549247420909717531155864257812500 : ℝ) * G8 t + (47287570863374983942236478230615067611694335937500000 : ℝ) * G10 t + (34345567193171533735464667449188232421875000000000000 : ℝ) * G12 t + (1324216620992611218594551086425781250000000000000000 : ℝ) * G14 t + (251611338357508182525634765625000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 6517900976 := by
  apply spherical_bound u hu Fcap10 125547895512313340327966498691375789919374554124975 6517900976 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (1663479160450226861328125000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1645987670384754648473098143776509973893409726781749 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8338402320065120477203893606695154276201026021953649 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (23509077154638207364752531383214704742862903935234375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1183765039675288908549247420909717531155864257812500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (47287570863374983942236478230615067611694335937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (34345567193171533735464667449188232421875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1324216620992611218594551086425781250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (251611338357508182525634765625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (266262905234164685000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * t^2 * (t^2 - ((326577 : ℝ) / 25000000))^2 * (t^2 - ((5498913 : ℝ) / 100000000))^2 * (t^2 - ((13123311 : ℝ) / 100000000))^2
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (19996482336045706000414757956992721809921215099138637525 : ℝ) + (262499968637624832537735724111206249698509581260298324751 : ℝ) * G2 t + (1330441002745506732784322429079678744419482785780729999726 : ℝ) * G4 t + (3752564522202614474317988267309599480235344370791445312500 : ℝ) * G6 t + (189036044730601076588243531790047814063430712890625000000 : ℝ) * G8 t + (7554957369869423721655806621744101728515625000000000000000 : ℝ) * G10 t + (5490205079013318598195887000976562500000000000000000000000 : ℝ) * G12 t + (211808635240293353657226562500000000000000000000000000000 : ℝ) * G14 t + (40273883516998291015625000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 6546100290 := by
  apply spherical_bound u hu Fcap11 19996482336045706000414757956992721809921215099138637525 6546100290 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (266262905234164685000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (262499968637624832537735724111206249698509581260298324751 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1330441002745506732784322429079678744419482785780729999726 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3752564522202614474317988267309599480235344370791445312500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (189036044730601076588243531790047814063430712890625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (7554957369869423721655806621744101728515625000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5490205079013318598195887000976562500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (211808635240293353657226562500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (40273883516998291015625000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (106547666398178977125000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * t^2 * (t^2 - ((654369 : ℝ) / 50000000))^2 * (t^2 - ((688127 : ℝ) / 12500000))^2 * (t^2 - ((262631 : ℝ) / 2000000))^2
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (7963246581518285933545154760789122473063718005780975 : ℝ) + (104687844933335360682764261536057744664197395500402489 : ℝ) * G2 t + (530904578005360550019405544119454611370868687773215264 : ℝ) * G4 t + (1498108401150552251623681330487065210487086865747343750 : ℝ) * G6 t + (75498823122166624129699320073623020552977910156250000 : ℝ) * G8 t + (3018638003790296901790563672031582748046875000000000000 : ℝ) * G10 t + (2194640751619083522708342128222656250000000000000000000 : ℝ) * G12 t + (84709903860192120063232421875000000000000000000000000 : ℝ) * G14 t + (16115982441318511962890625000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 6574483706 := by
  apply spherical_bound u hu Fcap12 7963246581518285933545154760789122473063718005780975 6574483706 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (106547666398178977125000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (104687844933335360682764261536057744664197395500402489 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (530904578005360550019405544119454611370868687773215264 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1498108401150552251623681330487065210487086865747343750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (75498823122166624129699320073623020552977910156250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3018638003790296901790563672031582748046875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2194640751619083522708342128222656250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (84709903860192120063232421875000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (16115982441318511962890625000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (426360716729415314000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * t^2 * (t^2 - ((131117 : ℝ) / 10000000))^2 * (t^2 - ((2756543 : ℝ) / 50000000))^2 * (t^2 - ((1313979 : ℝ) / 10000000))^2
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (31710589203092706668656225770394475234430962152549775 : ℝ) + (417467436912062754068305694242950576979262310571079241 : ℝ) * G2 t + (2118290023974131277909360787947607614719561258952904466 : ℝ) * G4 t + (5980045785111542909118701126622301825275550223034375000 : ℝ) * G6 t + (301497961432010316683088412736227143967523437500000000 : ℝ) * G8 t + (12059905902635149290485380195651949726562500000000000000 : ℝ) * G10 t + (8772053245628222045566158369531250000000000000000000000 : ℝ) * G12 t + (338768140512575365077148437500000000000000000000000000 : ℝ) * G14 t + (64489651033752441406250000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 6603054962 := by
  apply spherical_bound u hu Fcap13 31710589203092706668656225770394475234430962152549775 6603054962 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (426360716729415314000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (417467436912062754068305694242950576979262310571079241 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2118290023974131277909360787947607614719561258952904466 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (5980045785111542909118701126622301825275550223034375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (301497961432010316683088412736227143967523437500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12059905902635149290485380195651949726562500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (8772053245628222045566158369531250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (338768140512575365077148437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (64489651033752441406250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (2729797131422474960000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((1314563 : ℝ) / 100000000))^2 * (t^2 - ((5521163 : ℝ) / 100000000))^2 * (t^2 - ((13151063 : ℝ) / 100000000))^2
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (202020453387301025698266383294703497416301689758575086975 : ℝ) + (2663071507147945321153584414102143736873521379708581501529 : ℝ) * G2 t + (13519355975349066212408626866194775296265309355672412664554 : ℝ) * G4 t + (38181665857024937210692852957853328905851077946972406250000 : ℝ) * G6 t + (1925844810423494916751699903055405644570871093750000000000 : ℝ) * G8 t + (77070267276332690784321417679785703710937500000000000000000 : ℝ) * G10 t + (56088959137526716572356933945312500000000000000000000000000 : ℝ) * G12 t + (2167434714712468799941406250000000000000000000000000000000 : ℝ) * G14 t + (412898415568847656250000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 6631814511 := by
  apply spherical_bound u hu Fcap14 202020453387301025698266383294703497416301689758575086975 6631814511 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (2729797131422474960000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2663071507147945321153584414102143736873521379708581501529 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (13519355975349066212408626866194775296265309355672412664554 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (38181665857024937210692852957853328905851077946972406250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1925844810423494916751699903055405644570871093750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (77070267276332690784321417679785703710937500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (56088959137526716572356933945312500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2167434714712468799941406250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (412898415568847656250000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (133344037737110970000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * t^2 * (t^2 - ((1317003 : ℝ) / 100000000))^2 * (t^2 - ((5527281 : ℝ) / 100000000))^2 * (t^2 - ((3289827 : ℝ) / 25000000))^2
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (9820390351124990813944362161555716198773834506250242175 : ℝ) + (129645430702151809606543588272678535124631800143549691187 : ℝ) * G2 t + (658544186002488889006037621319436239251789429837221324012 : ℝ) * G4 t + (1860707834284078524415109742239013744657155585293671875000 : ℝ) * G6 t + (93891267057089967595444051887686621710802832031250000000 : ℝ) * G8 t + (3759017783193627911617527713178956435546875000000000000000 : ℝ) * G10 t + (2736913036910440495427875994140625000000000000000000000000 : ℝ) * G12 t + (105814634012629507753906250000000000000000000000000000000 : ℝ) * G14 t + (20169096550598144531250000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 6660765698 := by
  apply spherical_bound u hu Fcap15 9820390351124990813944362161555716198773834506250242175 6660765698 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (133344037737110970000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (129645430702151809606543588272678535124631800143549691187 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (658544186002488889006037621319436239251789429837221324012 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1860707834284078524415109742239013744657155585293671875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (93891267057089967595444051887686621710802832031250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3759017783193627911617527713178956435546875000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2736913036910440495427875994140625000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (105814634012629507753906250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (20169096550598144531250000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (27319748713689311264000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * t^2 * (t^2 - ((263889 : ℝ) / 20000000))^2 * (t^2 - ((5535371 : ℝ) / 100000000))^2 * (t^2 - ((1317059 : ℝ) / 10000000))^2
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (2002023611932642906414872389878067343327953324837434775 : ℝ) + (26465756303122822607569150069521314911190164620250936641 : ℝ) * G2 t + (134501347100213546891756941213565375231196415087447876866 : ℝ) * G4 t + (380189306680489511951109944649932597219740883479534375000 : ℝ) * G6 t + (19192548353469064892413247361616274027504476562500000000 : ℝ) * G8 t + (768751434708071672405601217984309121406250000000000000000 : ℝ) * G10 t + (560018627081907063405222966443750000000000000000000000000 : ℝ) * G12 t + (21664522890126455423734375000000000000000000000000000000 : ℝ) * G14 t + (4132278119782226562500000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 6689909473 := by
  apply spherical_bound u hu Fcap16 2002023611932642906414872389878067343327953324837434775 6689909473 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (27319748713689311264000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (26465756303122822607569150069521314911190164620250936641 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (134501347100213546891756941213565375231196415087447876866 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (380189306680489511951109944649932597219740883479534375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (19192548353469064892413247361616274027504476562500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (768751434708071672405601217984309121406250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (560018627081907063405222966443750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (21664522890126455423734375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4132278119782226562500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (10676031511567071650000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * t^2 * (t^2 - ((1321889 : ℝ) / 100000000))^2 * (t^2 - ((5541499 : ℝ) / 100000000))^2 * (t^2 - ((329471 : ℝ) / 2500000))^2
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (778544816515452447734887382961880520495752301594807975 : ℝ) + (10307347848641067572441708578961192924633120173390473569 : ℝ) * G2 t + (52413631742478800175156461541591189219228404551738634344 : ℝ) * G4 t + (148221777401669669839986328535639660357418485410411718750 : ℝ) * G6 t + (7485579485792617731065799440778217304613373535156250000 : ℝ) * G8 t + (299959361323920349651795549161017947119140625000000000000 : ℝ) * G10 t + (218612616720928448715308553798828125000000000000000000000 : ℝ) * G12 t + (8461322749695074573681640625000000000000000000000000000 : ℝ) * G14 t + (1614814685292053222656250000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 6719248995 := by
  apply spherical_bound u hu Fcap17 778544816515452447734887382961880520495752301594807975 6719248995 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (10676031511567071650000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10307347848641067572441708578961192924633120173390473569 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (52413631742478800175156461541591189219228404551738634344 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (148221777401669669839986328535639660357418485410411718750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (7485579485792617731065799440778217304613373535156250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (299959361323920349651795549161017947119140625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (218612616720928448715308553798828125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (8461322749695074573681640625000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1614814685292053222656250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (17088459247704689460000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * t^2 * (t^2 - ((13253 : ℝ) / 1000000))^2 * (t^2 - ((2774801 : ℝ) / 50000000))^2 * (t^2 - ((1319013 : ℝ) / 10000000))^2
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (1239927967423931214281954966495605080956573653046975 : ℝ) + (16437806942207616424949998228567089375113937369567129 : ℝ) * G2 t + (83628040062799103585505147951711450147541821219332654 : ℝ) * G4 t + (236591643538146734600149642301848606971441879377812500 : ℝ) * G6 t + (11953617729777497279650525208165215627926640625000000 : ℝ) * G8 t + (479228432610084610928706562470448905859375000000000000 : ℝ) * G10 t + (349453171393670183536680405296875000000000000000000000 : ℝ) * G12 t + (13533813089256439634101562500000000000000000000000000 : ℝ) * G14 t + (2584733373286743164062500000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 6748785536 := by
  apply spherical_bound u hu Fcap18 1239927967423931214281954966495605080956573653046975 6748785536 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (17088459247704689460000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (16437806942207616424949998228567089375113937369567129 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (83628040062799103585505147951711450147541821219332654 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (236591643538146734600149642301848606971441879377812500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11953617729777497279650525208165215627926640625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (479228432610084610928706562470448905859375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (349453171393670183536680405296875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (13533813089256439634101562500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2584733373286743164062500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (17095269433647944000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((1327751 : ℝ) / 100000000))^2 * (t^2 - ((277787 : ℝ) / 5000000))^2 * (t^2 - ((2639677 : ℝ) / 20000000))^2
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (1234359560994989493313510983642190776665738464687725 : ℝ) + (16388706679144741282944075556692194106533785167292359 : ℝ) * G2 t + (83427293417707349946668162258155973918433746569792134 : ℝ) * G4 t + (236129494012975531456861707656357362584766871742187500 : ℝ) * G6 t + (11935233673605272210746482393352651378462890625000000 : ℝ) * G8 t + (478693947595432020925885912858591406250000000000000000 : ℝ) * G10 t + (349221352450082452341770639062500000000000000000000000 : ℝ) * G12 t + (13531584884178358851562500000000000000000000000000000 : ℝ) * G14 t + (2585763455322265625000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 6778521633 := by
  apply spherical_bound u hu Fcap19 1234359560994989493313510983642190776665738464687725 6778521633 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (17095269433647944000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (16388706679144741282944075556692194106533785167292359 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (83427293417707349946668162258155973918433746569792134 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (236129494012975531456861707656357362584766871742187500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (11935233673605272210746482393352651378462890625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (478693947595432020925885912858591406250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (349221352450082452341770639062500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (13531584884178358851562500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (2585763455322265625000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (4275520244084269565000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * t^2 * (t^2 - ((665103 : ℝ) / 50000000))^2 * (t^2 - ((2780941 : ℝ) / 50000000))^2 * (t^2 - ((13209683 : ℝ) / 100000000))^2
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (307179221958774052394737353967210658201326490502261500975 : ℝ) + (4084304960160875145356308284734370323540997245616308349289 : ℝ) * G2 t + (20802168830939320637629078777661298350954850659068953098314 : ℝ) * G4 t + (58902366708562504964458256662229674274561709200829906250000 : ℝ) * G6 t + (2978494513918840425782464808710717546960972265625000000000 : ℝ) * G8 t + (119515141497867489804191295407020047304687500000000000000000 : ℝ) * G10 t + (87234261118898651266050121620605468750000000000000000000000 : ℝ) * G12 t + (3382071525858489584261474609375000000000000000000000000000 : ℝ) * G14 t + (646698435643463134765625000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 6808459599 := by
  apply spherical_bound u hu Fcap20 307179221958774052394737353967210658201326490502261500975 6808459599 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (4275520244084269565000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (4084304960160875145356308284734370323540997245616308349289 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (20802168830939320637629078777661298350954850659068953098314 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (58902366708562504964458256662229674274561709200829906250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2978494513918840425782464808710717546960972265625000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (119515141497867489804191295407020047304687500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (87234261118898651266050121620605468750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (3382071525858489584261474609375000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (646698435643463134765625000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (267326466808938941250000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * t^2 * (t^2 - ((1332663 : ℝ) / 100000000))^2 * (t^2 - ((5570003 : ℝ) / 100000000))^2 * (t^2 - ((1652243 : ℝ) / 12500000))^2
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (19111271953964767803430229539151495010632298428136610775 : ℝ) + (254482306669993746955631188975828679669587871096088513681 : ℝ) * G2 t + (1296856876956937509092212030820407586161773159098838621656 : ℝ) * G4 t + (3673743019669712325522326789895883028045277730473855468750 : ℝ) * G6 t + (185847190637808471204251329715892781743986584472656250000 : ℝ) * G8 t + (7460556045942221554880912249522610359497070312500000000000 : ℝ) * G10 t + (5448048947125536996397317170166015625000000000000000000000 : ℝ) * G12 t + (211333607861415147451782226562500000000000000000000000000 : ℝ) * G14 t + (40434753672523498535156250000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 6838601122 := by
  apply spherical_bound u hu Fcap21 19111271953964767803430229539151495010632298428136610775 6838601122 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (267326466808938941250000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (254482306669993746955631188975828679669587871096088513681 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1296856876956937509092212030820407586161773159098838621656 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3673743019669712325522326789895883028045277730473855468750 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (185847190637808471204251329715892781743986584472656250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (7460556045942221554880912249522610359497070312500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5448048947125536996397317170166015625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (211333607861415147451782226562500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (40434753672523498535156250000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (43816212817799644006400000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * t^2 * (t^2 - ((1335123 : ℝ) / 100000000))^2 * (t^2 - ((1115231 : ℝ) / 20000000))^2 * (t^2 - ((52917 : ℝ) / 400000))^2
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (3116809037098566180912258494439519857636809216268775 : ℝ) + (41563234188495370191477434692594742698287542938542001 : ℝ) * G2 t + (211919602657256759603046956760878228182954359953398226 : ℝ) * G4 t + (600578673299196849572627809969711662686971313731125000 : ℝ) * G6 t + (30394885544571714918053748892756448899133362500000000 : ℝ) * G8 t + (1220716770269302217839984603629487054125000000000000000 : ℝ) * G10 t + (891879572706669241266049421790000000000000000000000000 : ℝ) * G12 t + (34616405055416576279800000000000000000000000000000000 : ℝ) * G14 t + (6627468627776562500000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 6868949425 := by
  apply spherical_bound u hu Fcap22 3116809037098566180912258494439519857636809216268775 6868949425 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (43816212817799644006400000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (41563234188495370191477434692594742698287542938542001 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (211919602657256759603046956760878228182954359953398226 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (600578673299196849572627809969711662686971313731125000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (30394885544571714918053748892756448899133362500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1220716770269302217839984603629487054125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (891879572706669241266049421790000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (34616405055416576279800000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (6627468627776562500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (3424504748975951872000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * t^2 * (t^2 - ((267517 : ℝ) / 20000000))^2 * (t^2 - ((5584289 : ℝ) / 100000000))^2 * (t^2 - ((2647503 : ℝ) / 20000000))^2
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (242386502147625322242744267385850709973007295319311925 : ℝ) + (3237107154005304024009694844365211953687807212730799477 : ℝ) * G2 t + (16514417213048732487933123949165657632055147936411487552 : ℝ) * G4 t + (46822510641033192745334977662701398378285348019000000000 : ℝ) * G6 t + (2370655939404388543742264909325051485427000000000000000 : ℝ) * G8 t + (95251557518936902390915866335861700000000000000000000000 : ℝ) * G10 t + (69625640355422945916105398800000000000000000000000000000 : ℝ) * G12 t + (2703815952197500327000000000000000000000000000000000000 : ℝ) * G14 t + (517977167125000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 6899505480 := by
  apply spherical_bound u hu Fcap23 242386502147625322242744267385850709973007295319311925 6899505480 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (3424504748975951872000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (3237107154005304024009694844365211953687807212730799477 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (16514417213048732487933123949165657632055147936411487552 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (46822510641033192745334977662701398378285348019000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2370655939404388543742264909325051485427000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (95251557518936902390915866335861700000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (69625640355422945916105398800000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2703815952197500327000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (517977167125000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (27406945143283860000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((1340051 : ℝ) / 100000000))^2 * (t^2 - ((5590451 : ℝ) / 100000000))^2 * (t^2 - ((6622891 : ℝ) / 50000000))^2
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (1930278367555525176563070597994099231951320835616944975 : ℝ) + (25819232514312572594335296820157739831382006158348915529 : ℝ) * G2 t + (131797191220872298313629689864881036086899303654841345554 : ℝ) * G4 t + (373845784351585933724399481156008840349659048019609375000 : ℝ) * G6 t + (18935955516029424378950915536888846248294726562500000000 : ℝ) * G8 t + (761158018887534481102389631746568173828125000000000000000 : ℝ) * G10 t + (556632823903544746546555855468750000000000000000000000000 : ℝ) * G12 t + (21626894455400754824218750000000000000000000000000000000 : ℝ) * G14 t + (4145467109985351562500000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 56 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 6930272845 := by
  apply spherical_bound u hu Fcap24 1930278367555525176563070597994099231951320835616944975 6930272845 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (27406945143283860000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (25819232514312572594335296820157739831382006158348915529 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (131797191220872298313629689864881036086899303654841345554 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (373845784351585933724399481156008840349659048019609375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (18935955516029424378950915536888846248294726562500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (761158018887534481102389631746568173828125000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (556632823903544746546555855468750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (21626894455400754824218750000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (4145467109985351562500000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap24]

end JointDZ.Dim56
