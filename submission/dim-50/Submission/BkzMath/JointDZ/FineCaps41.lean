import Submission.BkzMath.JointDZ.Harmonic41
open scoped BigOperators
namespace JointDZ.Dim41
set_option maxHeartbeats 2000000

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (2346126719778784305790875000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * t^2 * (t^2 - ((2657147 : ℝ) / 100000000))^2 * (t^2 - ((5373971 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (36970065754807398177168712890260471276507924800 : ℝ) + (536746641801126890256389570124143650430677654647 : ℝ) * G2 t + (2136420212497233921717949340200718527664669729847 : ℝ) * G4 t + (4301363083589145861020204335094772848510500000000 : ℝ) * G6 t + (975059285922337705886723670425587500000000000000 : ℝ) * G8 t + (1003415487902065157684047500000000000000000000000 : ℝ) * G10 t + (38079499106320875000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 35921067 := by
  apply spherical_bound u hu Fcap0 36970065754807398177168712890260471276507924800 35921067 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (2346126719778784305790875000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (536746641801126890256389570124143650430677654647 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2136420212497233921717949340200718527664669729847 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4301363083589145861020204335094772848510500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (975059285922337705886723670425587500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1003415487902065157684047500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (38079499106320875000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (1410804144417373693295000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * t^2 * (t^2 - ((265821 : ℝ) / 10000000))^2 * (t^2 - ((10755519 : ℝ) / 100000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (22086675833749983407450853817302627305071400 : ℝ) + (321924984096488018512953046220026756276380771 : ℝ) * G2 t + (1282321832915550726597455259188458986871309371 : ℝ) * G4 t + (2582987700813372676141787478513234857900000000 : ℝ) * G6 t + (585784385448241065812146882345500000000000000 : ℝ) * G8 t + (603095215522746781470300000000000000000000000 : ℝ) * G10 t + (22898471213695000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 36144584 := by
  apply spherical_bound u hu Fcap1 22086675833749983407450853817302627305071400 36144584 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (1410804144417373693295000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (321924984096488018512953046220026756276380771 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1282321832915550726597455259188458986871309371 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2582987700813372676141787478513234857900000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (585784385448241065812146882345500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (603095215522746781470300000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (22898471213695000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (1614252489492198393487289062500000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * t^2 * (t^2 - ((2659271 : ℝ) / 100000000))^2 * (t^2 - ((1344977 : ℝ) / 12500000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (25108290388965572716123649611926546472379501200 : ℝ) + (367430765047798596638800185776847152013417791493 : ℝ) * G2 t + (1464826598146436517042868758649711901176913290293 : ℝ) * G4 t + (2952097892093542739809103124299701451885875000000 : ℝ) * G6 t + (669763649070469193221059336612982031250000000000 : ℝ) * G8 t + (689812354430335554909628593750000000000000000000 : ℝ) * G10 t + (26200599359266664062500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 36370728 := by
  apply spherical_bound u hu Fcap2 25108290388965572716123649611926546472379501200 36370728 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (1614252489492198393487289062500000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (367430765047798596638800185776847152013417791493 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1464826598146436517042868758649711901176913290293 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2952097892093542739809103124299701451885875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (669763649070469193221059336612982031250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (689812354430335554909628593750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (26200599359266664062500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (9227987815956548031855000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * t^2 * (t^2 - ((1330983 : ℝ) / 50000000))^2 * (t^2 - ((2153479 : ℝ) / 20000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (142584803893274751746248681560358948794980275 : ℝ) + (2094873330872936767488924877457027824444926326 : ℝ) * G2 t + (8357512174185250842839944082312534229349946051 : ℝ) * G4 t + (16851116810738309055116162335763365353700000000 : ℝ) * G6 t + (3824846493371395532023558889869500000000000000 : ℝ) * G8 t + (3941222742230937477366300000000000000000000000 : ℝ) * G10 t + (149777567779455000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 36599549 := by
  apply spherical_bound u hu Fcap3 142584803893274751746248681560358948794980275 36599549 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (9227987815956548031855000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (2094873330872936767488924877457027824444926326 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8357512174185250842839944082312534229349946051 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (16851116810738309055116162335763365353700000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (3824846493371395532023558889869500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (3941222742230937477366300000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (149777567779455000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (258486940012474191674906250000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * t^2 * (t^2 - ((665757 : ℝ) / 25000000))^2 * (t^2 - ((10771691 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (3967864391355849719310811199436987758420592800 : ℝ) + (58533315839158867260709878820571807341725264317 : ℝ) * G2 t + (233718059054974864708939480849448192471054671517 : ℝ) * G4 t + (471480327994113731041871300043953997887750000000 : ℝ) * G6 t + (107059306656222944983555802363128125000000000000 : ℝ) * G8 t + (110357741929984457431149375000000000000000000000 : ℝ) * G10 t + (4195448233132406250000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 36831089 := by
  apply spherical_bound u hu Fcap4 3967864391355849719310811199436987758420592800 36831089 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (258486940012474191674906250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (58533315839158867260709878820571807341725264317 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (233718059054974864708939480849448192471054671517 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (471480327994113731041871300043953997887750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (107059306656222944983555802363128125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (110357741929984457431149375000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4195448233132406250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (1616189011348901770667906250000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * t^2 * (t^2 - ((666431 : ℝ) / 25000000))^2 * (t^2 - ((10779273 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (24643385670028903003690998416826347146225375200 : ℝ) + (365007274139364416028422653634089036518432879853 : ℝ) * G2 t + (1458479434756428511715752995532330983655457504653 : ℝ) * G4 t + (2943601301694891359550010351097583919283250000000 : ℝ) * G6 t + (668704836499398968509677677156503125000000000000 : ℝ) * G8 t + (689637023553730004313133125000000000000000000000 : ℝ) * G10 t + (26232030646285406250000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 37065409 := by
  apply spherical_bound u hu Fcap5 24643385670028903003690998416826347146225375200 37065409 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (1616189011348901770667906250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (365007274139364416028422653634089036518432879853 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1458479434756428511715752995532330983655457504653 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2943601301694891359550010351097583919283250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (668704836499398968509677677156503125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (689637023553730004313133125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (26232030646285406250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (34492475234244482638375500000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * t^2 * (t^2 - ((2666787 : ℝ) / 100000000))^2 * (t^2 - ((10783569 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (522460856820458380429574091988137913596002216400 : ℝ) + (7770431556273887122397669725660608758812630406071 : ℝ) * G2 t + (31075302841764922756713366010750206398764628189671 : ℝ) * G4 t + (62750050169459517084976244093402235553548000000000 : ℝ) * G6 t + (14260844763614233015791322743264900000000000000000 : ℝ) * G8 t + (14712717045042595836241880000000000000000000000000 : ℝ) * G10 t + (559840254485935500000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 37302543 := by
  apply spherical_bound u hu Fcap6 522460856820458380429574091988137913596002216400 37302543 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (34492475234244482638375500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (7770431556273887122397669725660608758812630406071 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (31075302841764922756713366010750206398764628189671 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (62750050169459517084976244093402235553548000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (14260844763614233015791322743264900000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (14712717045042595836241880000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (559840254485935500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (1617480670846888756986000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * t^2 * (t^2 - ((2667849 : ℝ) / 100000000))^2 * (t^2 - ((5395577 : ℝ) / 50000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (24335584987338082899868658133793291014574458575 : ℝ) + (363432588334695368656555205071869622229750914463 : ℝ) * G2 t + (1454531079352340157511432783683940109911176455888 : ℝ) * G4 t + (2938517807445698650772332143062863778696000000000 : ℝ) * G6 t + (668113796315177836153925181263400000000000000000 : ℝ) * G8 t + (689599383848866467250680000000000000000000000000 : ℝ) * G10 t + (26252995305306000000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 37542565 := by
  apply spherical_bound u hu Fcap7 24335584987338082899868658133793291014574458575 37542565 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (1617480670846888756986000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (363432588334695368656555205071869622229750914463 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1454531079352340157511432783683940109911176455888 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2938517807445698650772332143062863778696000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (668113796315177836153925181263400000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (689599383848866467250680000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (26252995305306000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (2589002710518300272966962500000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * t^2 * (t^2 - ((667637 : ℝ) / 25000000))^2 * (t^2 - ((215909 : ℝ) / 2000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (38691020901243204779061317445848716547420800 : ℝ) + (580236846288449045964695149890381351782019837 : ℝ) * G2 t + (2324123934295275763598697895320486909324599037 : ℝ) * G4 t + (4697708100406980650132711242869279274090000000 : ℝ) * G6 t + (1068532713450444578582741135998665000000000000 : ℝ) * G8 t + (1103328843265767125898019500000000000000000000 : ℝ) * G10 t + (42021569240189962500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 37785499 := by
  apply spherical_bound u hu Fcap8 38691020901243204779061317445848716547420800 37785499 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (2589002710518300272966962500000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (580236846288449045964695149890381351782019837 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2324123934295275763598697895320486909324599037 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4697708100406980650132711242869279274090000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1068532713450444578582741135998665000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1103328843265767125898019500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (42021569240189962500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (632333143080608150206604003906250000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * t^2 * (t^2 - ((267161 : ℝ) / 10000000))^2 * (t^2 - ((84373 : ℝ) / 781250))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (9386355008012774116470680450403789485800 : ℝ) + (141359985798134642142482555062448521403637 : ℝ) * G2 t + (566701583494132877440212634856321727230337 : ℝ) * G4 t + (1146045462203981626529029015772231096875000 : ℝ) * G6 t + (260783187510294328820697584699340820312500 : ℝ) * G8 t + (269375691525994421919396972656250000000000 : ℝ) * G10 t + (10263268882213439941406250000000000000000 : ℝ) * G12 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 38031430 := by
  apply spherical_bound u hu Fcap9 9386355008012774116470680450403789485800 38031430 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (632333143080608150206604003906250000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (141359985798134642142482555062448521403637 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (566701583494132877440212634856321727230337 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1146045462203981626529029015772231096875000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (260783187510294328820697584699340820312500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (269375691525994421919396972656250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (10263268882213439941406250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (2159225503312195118346218750000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * t^2 * (t^2 - ((2674311 : ℝ) / 100000000))^2 * (t^2 - ((2701833 : ℝ) / 25000000))^2
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (31831675635410987050946934227777415638730239600 : ℝ) + (481413859269247300618843543775184095948402814519 : ℝ) * G2 t + (1931341294554664161740584844812077785889922574919 : ℝ) * G4 t + (3907639162897736150809848019920967980580250000000 : ℝ) * G6 t + (889584391386966661274712331931259375000000000000 : ℝ) * G8 t + (919335576275899365828800625000000000000000000000 : ℝ) * G10 t + (35045943993798718750000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 38280387 := by
  apply spherical_bound u hu Fcap10 31831675635410987050946934227777415638730239600 38280387 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (2159225503312195118346218750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (481413859269247300618843543775184095948402814519 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1931341294554664161740584844812077785889922574919 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3907639162897736150809848019920967980580250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (889584391386966661274712331931259375000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (919335576275899365828800625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (35045943993798718750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (1620065537667306093296625000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * t^2 * (t^2 - ((2675373 : ℝ) / 100000000))^2 * (t^2 - ((5405813 : ℝ) / 50000000))^2
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (23721090647940880215043903711023557826140796425 : ℝ) + (360295251854641379395515325507307734062908018862 : ℝ) * G2 t + (1446686798012376345307852203651218612413267222437 : ℝ) * G4 t + (2928539055875444595283529576441746936176500000000 : ℝ) * G6 t + (666960073070344685356236258917362500000000000000 : ℝ) * G8 t + (689522630314351267541677500000000000000000000000 : ℝ) * G10 t + (26294949745766625000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 38532448 := by
  apply spherical_bound u hu Fcap11 23721090647940880215043903711023557826140796425 38532448 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (1620065537667306093296625000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (360295251854641379395515325507307734062908018862 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1446686798012376345307852203651218612413267222437 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2928539055875444595283529576441746936176500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (666960073070344685356236258917362500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (689522630314351267541677500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (26294949745766625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (926121186763334930365593750000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * t^2 * (t^2 - ((669109 : ℝ) / 25000000))^2 * (t^2 - ((10819217 : ℝ) / 100000000))^2
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (13466714425860536776939605890471494908949853600 : ℝ) + (205424643788965590044846948835250605318565565979 : ℝ) * G2 t + (825468978323635717961309529140404964859865712379 : ℝ) * G4 t + (1671800810903642048792117595124110229450250000000 : ℝ) * G6 t + (380911981129452515971317206785696875000000000000 : ℝ) * G8 t + (393978488926927054835956875000000000000000000000 : ℝ) * G10 t + (15031682051268093750000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 38787658 := by
  apply spherical_bound u hu Fcap12 13466714425860536776939605890471494908949853600 38787658 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (926121186763334930365593750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (205424643788965590044846948835250605318565565979 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (825468978323635717961309529140404964859865712379 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1671800810903642048792117595124110229450250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (380911981129452515971317206785696875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (393978488926927054835956875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (15031682051268093750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (25941739919835783092626500000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * t^2 * (t^2 - ((2679139 : ℝ) / 100000000))^2 * (t^2 - ((10823511 : ℝ) / 100000000))^2
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (374615041149013094360826353879256915019696170800 : ℝ) + (5739395510115296636797017529699477813532810909837 : ℝ) * G2 t + (23081970590549769475704793484758161972063114739037 : ℝ) * G4 t + (46771264256820676289449763639289441073550000000000 : ℝ) * G6 t + (10661033182608038523283332266070300000000000000000 : ℝ) * G8 t + (11031082486314812920078500000000000000000000000000 : ℝ) * G10 t + (421055032435306500000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 39046084 := by
  apply spherical_bound u hu Fcap13 374615041149013094360826353879256915019696170800 39046084 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (25941739919835783092626500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5739395510115296636797017529699477813532810909837 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (23081970590549769475704793484758161972063114739037 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (46771264256820676289449763639289441073550000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (10661033182608038523283332266070300000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (11031082486314812920078500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (421055032435306500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (268472845294128548521041870117187500000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * t^2 * (t^2 - ((1340101 : ℝ) / 50000000))^2 * (t^2 - ((42309 : ℝ) / 390625))^2
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (3849852550355969688848247846663005227200 : ℝ) + (59241239203438457429795335150404570181208 : ℝ) * G2 t + (238431935135726961191041333908286619641508 : ℝ) * G4 t + (483368309771896818542014047397239146484375 : ℝ) * G6 t + (110227453912711137143216113478851318359375 : ℝ) * G8 t + (114105861246074008845748901367187500000000 : ℝ) * G10 t + (4357527403043746948242187500000000000000 : ℝ) * G12 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 39307784 := by
  apply spherical_bound u hu Fcap14 3849852550355969688848247846663005227200 39307784 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (268472845294128548521041870117187500000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (59241239203438457429795335150404570181208 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (238431935135726961191041333908286619641508 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (483368309771896818542014047397239146484375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (110227453912711137143216113478851318359375 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (114105861246074008845748901367187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4357527403043746948242187500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (39576889469601168646500000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * t^2 * (t^2 - ((2682907 : ℝ) / 100000000))^2 * (t^2 - ((5417699 : ℝ) / 50000000))^2
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (563563782424137547779118395016759272507655675 : ℝ) + (8710548443454893809312125432922058389815199407 : ℝ) * G2 t + (35086959046246210435558069443364120907307543732 : ℝ) * G4 t + (71167601165615743808264808142708821790000000000 : ℝ) * G6 t + (16235817994427639843717949147450000000000000000 : ℝ) * G8 t + (16813704733331469861450000000000000000000000000 : ℝ) * G10 t + (642364333726500000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 39572825 := by
  apply spherical_bound u hu Fcap15 563563782424137547779118395016759272507655675 39572825 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (39576889469601168646500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8710548443454893809312125432922058389815199407 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (35086959046246210435558069443364120907307543732 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (71167601165615743808264808142708821790000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (16235817994427639843717949147450000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (16813704733331469861450000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (642364333726500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (259727923738185451291916250000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * t^2 * (t^2 - ((268397 : ℝ) / 10000000))^2 * (t^2 - ((5421497 : ℝ) / 50000000))^2
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (3672337841284569535760826171922708591989780800 : ℝ) + (57013424224936064753833632639740225273068413237 : ℝ) * G2 t + (229832920732130452060920243740175532930478632437 : ℝ) * G4 t + (466397921611462037056187695027053016249400000000 : ℝ) * G6 t + (106448612300668942408068191550939000000000000000 : ℝ) * G8 t + (110288124102438191025666900000000000000000000000 : ℝ) * G10 t + (4215590384140616250000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 39841269 := by
  apply spherical_bound u hu Fcap16 3672337841284569535760826171922708591989780800 39841269 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (259727923738185451291916250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (57013424224936064753833632639740225273068413237 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (229832920732130452060920243740175532930478632437 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (466397921611462037056187695027053016249400000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (106448612300668942408068191550939000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (110288124102438191025666900000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4215590384140616250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (405986676864760126737164062500000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * t^2 * (t^2 - ((335629 : ℝ) / 12500000))^2 * (t^2 - ((10847287 : ℝ) / 100000000))^2
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (5699971873192569857136802356399677095444463800 : ℝ) + (88893155639717542811363221447708072464988752357 : ℝ) * G2 t + (358660796532629737005397333694559078231919288557 : ℝ) * G4 t + (728199828393830062632284897128473339112375000000 : ℝ) * G6 t + (166268733368725864034118952755044531250000000000 : ℝ) * G8 t + (172330219443853780633993593750000000000000000000 : ℝ) * G10 t + (6589486053126539062500000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 40113178 := by
  apply spherical_bound u hu Fcap17 5699971873192569857136802356399677095444463800 40113178 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (405986676864760126737164062500000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (88893155639717542811363221447708072464988752357 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (358660796532629737005397333694559078231919288557 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (728199828393830062632284897128473339112375000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (166268733368725864034118952755044531250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (172330219443853780633993593750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6589486053126539062500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (259935043286366755780646250000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * t^2 * (t^2 - ((134387 : ℝ) / 5000000))^2 * (t^2 - ((10851579 : ℝ) / 100000000))^2
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (3623512932768690045935023469156985936693142800 : ℝ) + (56767256469475329952571311919079761800673552917 : ℝ) * G2 t + (229232261906292912295929226219203482122430410117 : ℝ) * G4 t + (465656740867523972949091268738351331258450000000 : ℝ) * G6 t + (106366875258843578594946851193814125000000000000 : ℝ) * G8 t + (110288049290548687888311975000000000000000000000 : ℝ) * G10 t + (4218952098826946250000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 40388637 := by
  apply spherical_bound u hu Fcap18 3623512932768690045935023469156985936693142800 40388637 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (259935043286366755780646250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (56767256469475329952571311919079761800673552917 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (229232261906292912295929226219203482122430410117 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (465656740867523972949091268738351331258450000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (106366875258843578594946851193814125000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (110288049290548687888311975000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4218952098826946250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (65009658504236568824625000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * t^2 * (t^2 - ((2688803 : ℝ) / 100000000))^2 * (t^2 - ((5429589 : ℝ) / 50000000))^2
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (899727985850912710971503973265852533444139925 : ℝ) + (14159970762435232386050299168933786690822747802 : ℝ) * G2 t + (57223864602499236751122418108141487911878607877 : ℝ) * G4 t + (116298879095766464110960306412286053754500000000 : ℝ) * G6 t + (26577112693516966371774836699962500000000000000 : ℝ) * G8 t + (27569543951826803274652500000000000000000000000 : ℝ) * G10 t + (1055158364654625000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 40667688 := by
  apply spherical_bound u hu Fcap19 899727985850912710971503973265852533444139925 40667688 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (65009658504236568824625000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (14159970762435232386050299168933786690822747802 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (57223864602499236751122418108141487911878607877 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (116298879095766464110960306412286053754500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (26577112693516966371774836699962500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (27569543951826803274652500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1055158364654625000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (260142245385185039665346250000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * t^2 * (t^2 - ((1344933 : ℝ) / 50000000))^2 * (t^2 - ((1086347 : ℝ) / 10000000))^2
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (3574588793138320479514060816431268025600359200 : ℝ) + (56518364852012155019173752582829403909511096613 : ℝ) * G2 t + (228605923023120744491403155954289412923510737413 : ℝ) * G4 t + (464845650420894512163800828829746277039600000000 : ℝ) * G6 t + (106271772048280535873316312928371000000000000000 : ℝ) * G8 t + (110281325001881216134841400000000000000000000000 : ℝ) * G10 t + (4222315153375646250000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 40950432 := by
  apply spherical_bound u hu Fcap20 3574588793138320479514060816431268025600359200 40950432 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (260142245385185039665346250000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (56518364852012155019173752582829403909511096613 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (228605923023120744491403155954289412923510737413 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (464845650420894512163800828829746277039600000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (106271772048280535873316312928371000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (110281325001881216134841400000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4222315153375646250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (24818980921848587883108615875244140625000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * t^2 * (t^2 - ((84143 : ℝ) / 3125000))^2 * (t^2 - ((339721 : ℝ) / 3125000))^2
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (338544128588394285294056853766033213596800 : ℝ) + (5377642780872333749785022280367118233848477 : ℝ) * G2 t + (21767513498089548192053093529157433270251677 : ℝ) * G4 t + (44283251120133495335918368387224317000000000 : ℝ) * G6 t + (10128480959182004395157087900683593750000000 : ℝ) * G8 t + (10515678512126006340992431640625000000000000 : ℝ) * G10 t + (402831762609327793121337890625000000000000 : ℝ) * G12 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 41236923 := by
  apply spherical_bound u hu Fcap21 338544128588394285294056853766033213596800 41236923 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (24818980921848587883108615875244140625000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5377642780872333749785022280367118233848477 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (21767513498089548192053093529157433270251677 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (44283251120133495335918368387224317000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (10128480959182004395157087900683593750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (10515678512126006340992431640625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (402831762609327793121337890625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (104139812013856121178406500000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * t^2 * (t^2 - ((2693639 : ℝ) / 100000000))^2 * (t^2 - ((10875363 : ℝ) / 100000000))^2
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (1410237196318493496094165881206064285359490825200 : ℝ) + (22506946399212353938633668934940922344305160800853 : ℝ) * G2 t + (91183904027990190309425762317613769260847669975653 : ℝ) * G4 t + (185597541545576117785668193544490411201902000000000 : ℝ) * G6 t + (42467244550504403433159774856122300000000000000000 : ℝ) * G8 t + (44107194744483548582338980000000000000000000000000 : ℝ) * G10 t + (1690271819114686500000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 41527242 := by
  apply spherical_bound u hu Fcap22 1410237196318493496094165881206064285359490825200 41527242 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (104139812013856121178406500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (22506946399212353938633668934940922344305160800853 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (91183904027990190309425762317613769260847669975653 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (185597541545576117785668193544490411201902000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (42467244550504403433159774856122300000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (44107194744483548582338980000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1690271819114686500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (101739532545256563226500000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * t^2 * (t^2 - ((2694701 : ℝ) / 100000000))^2 * (t^2 - ((1360371 : ℝ) / 12500000))^2
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (1367594653738610728549248922314211185869485575 : ℝ) + (21929898174864624077509080039993776652607508743 : ℝ) * G2 t + (88915612484222788266080770280118274352738023168 : ℝ) * G4 t + (181067602880986157013854639344688708886000000000 : ℝ) * G6 t + (41449056803740748375212740036450000000000000000 : ℝ) * G8 t + (43069523678950286593110000000000000000000000000 : ℝ) * G10 t + (1651313377906500000000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 41821480 := by
  apply spherical_bound u hu Fcap23 1367594653738610728549248922314211185869485575 41821480 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (101739532545256563226500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (21929898174864624077509080039993776652607508743 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (88915612484222788266080770280118274352738023168 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (181067602880986157013854639344688708886000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (41449056803740748375212740036450000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (43069523678950286593110000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (1651313377906500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (3474091963129767274968750000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((1348707 : ℝ) / 50000000))^2 * (t^2 - ((5443629 : ℝ) / 50000000))^2
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (46355295878904179984043092479028673563289600 : ℝ) + (746891912331917521509573632787854395914016879 : ℝ) * G2 t + (3030860368278051780169743263430141778350727279 : ℝ) * G4 t + (6175233263223557801683062370746316056000000000 : ℝ) * G6 t + (1414191546361875604611769929525000000000000000 : ℝ) * G8 t + (1470060299795900803340000000000000000000000000 : ℝ) * G10 t + (56387270427468750000000000000000000000000000 : ℝ) * G12 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 41 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 42119690 := by
  apply spherical_bound u hu Fcap24 46355295878904179984043092479028673563289600 42119690 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (3474091963129767274968750000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (746891912331917521509573632787854395914016879 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (3030860368278051780169743263430141778350727279 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (6175233263223557801683062370746316056000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1414191546361875604611769929525000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1470060299795900803340000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (56387270427468750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6]
  · norm_num [Fcap24]

end JointDZ.Dim41
