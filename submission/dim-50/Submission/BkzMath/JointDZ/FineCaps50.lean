import Submission.BkzMath.JointDZ.Harmonic50
open scoped BigOperators
namespace JointDZ.Dim50
set_option maxHeartbeats 2000000

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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

noncomputable def Fcap0 (t : ℝ) : ℝ := (518429176235832678222656250000000000000000000000000000000000000 : ℝ) * (t^2 - ((6255001 : ℝ) / 25010001)) * (t^2 - ((59407 : ℝ) / 12500000))^2 * (t^2 - ((539327 : ℝ) / 12500000))^2 * (t^2 - ((12214667 : ℝ) / 100000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (358823882839830599433810365334174082961079385061525747 : ℝ) + (5543518756913608623584430878138124603370291776290055597 : ℝ) * G2 t + (26196075498255115666125133391989490901420881714062500000 : ℝ) * G4 t + (13084544611204060341434953735600710327213378906250000000 : ℝ) * G6 t + (97738485097399161834023388023361483764648437500000000000 : ℝ) * G8 t + (4235233671991466173843242786526679992675781250000000000 : ℝ) * G10 t + (2194258744743961042982339859008789062500000000000000000 : ℝ) * G12 t + (270461782451346516609191894531250000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2501 : ℝ) / 5001)) : N ≤ 757196715 := by
  apply spherical_bound u hu Fcap0 358823882839830599433810365334174082961079385061525747 757196715 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6255001 : ℝ) / 25010001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    have hscale : 0 ≤ (518429176235832678222656250000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5543518756913608623584430878138124603370291776290055597 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (26196075498255115666125133391989490901420881714062500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (13084544611204060341434953735600710327213378906250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (97738485097399161834023388023361483764648437500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4235233671991466173843242786526679992675781250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2194258744743961042982339859008789062500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (270461782451346516609191894531250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap0]

noncomputable def Fcap1 (t : ℝ) : ℝ := (159580469898203320312500000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1565001 : ℝ) / 6255001)) * (t^2 - ((59517 : ℝ) / 12500000))^2 * (t^2 - ((4318419 : ℝ) / 100000000))^2 * (t^2 - ((6111523 : ℝ) / 50000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (109712399152324405690353232228610074737810696521911991 : ℝ) + (1700944688262414135660166074025187255851384465969364041 : ℝ) * G2 t + (8043756210339493057121542409024508402907805826718750000 : ℝ) * G4 t + (4019698212012593191955683374694030010401123046875000000 : ℝ) * G6 t + (30039559694655544279761954906682672119140625000000000000 : ℝ) * G8 t + (1302281885465170147917536363601684570312500000000000000 : ℝ) * G10 t + (675045093219134444332122802734375000000000000000000000 : ℝ) * G12 t + (83252294260263442993164062500000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1251 : ℝ) / 2501)) : N ≤ 761976615 := by
  apply spherical_bound u hu Fcap1 109712399152324405690353232228610074737810696521911991 761976615 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1565001 : ℝ) / 6255001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    have hscale : 0 ≤ (159580469898203320312500000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1700944688262414135660166074025187255851384465969364041 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (8043756210339493057121542409024508402907805826718750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (4019698212012593191955683374694030010401123046875000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (30039559694655544279761954906682672119140625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1302281885465170147917536363601684570312500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (675045093219134444332122802734375000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (83252294260263442993164062500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap1]

noncomputable def Fcap2 (t : ℝ) : ℝ := (2075375678240952978515625000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6265009 : ℝ) / 25030009)) * (t^2 - ((238163 : ℝ) / 50000000))^2 * (t^2 - ((270009 : ℝ) / 6250000))^2 * (t^2 - ((12227929 : ℝ) / 100000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (1417431561986836419142286390612084182491151842433267683 : ℝ) + (22055655943486540517560774216955528247626687135251609333 : ℝ) * G2 t + (104394164063830648204202775694486232387450365645234375000 : ℝ) * G4 t + (52196720632503508305716449150166886551498474121093750000 : ℝ) * G6 t + (390235155600359692874758605438417842102050781250000000000 : ℝ) * G8 t + (16923979161698475513419425718784332275390625000000000000 : ℝ) * G10 t + (8775855173753095618557929992675781250000000000000000000 : ℝ) * G12 t + (1082712607474625110626220703125000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2503 : ℝ) / 5003)) : N ≤ 766811654 := by
  apply spherical_bound u hu Fcap2 1417431561986836419142286390612084182491151842433267683 766811654 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6265009 : ℝ) / 25030009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    have hscale : 0 ≤ (2075375678240952978515625000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (22055655943486540517560774216955528247626687135251609333 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (104394164063830648204202775694486232387450365645234375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (52196720632503508305716449150166886551498474121093750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (390235155600359692874758605438417842102050781250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (16923979161698475513419425718784332275390625000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (8775855173753095618557929992675781250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (1082712607474625110626220703125000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap2]

noncomputable def Fcap3 (t : ℝ) : ℝ := (155715406022719511718750000000000000000000000000000000000000 : ℝ) * (t^2 - ((391876 : ℝ) / 1565001)) * (t^2 - ((119129 : ℝ) / 25000000))^2 * (t^2 - ((86479 : ℝ) / 2000000))^2 * (t^2 - ((1529539 : ℝ) / 12500000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (105632719242147884089400211552167262204164939223239 : ℝ) + (1649593132334448344776763179255585553656122767951439 : ℝ) * G2 t + (7813729916452321479795582606289853720408495831250000 : ℝ) * G4 t + (3908747047525444833921556347639712851272265625000000 : ℝ) * G6 t + (29235698732548926358785005891292377929687500000000000 : ℝ) * G8 t + (1268490215158872018375673931121826171875000000000000 : ℝ) * G10 t + (658094160701945439548492431640625000000000000000000 : ℝ) * G12 t + (81235910705924034118652343750000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((626 : ℝ) / 1251)) : N ≤ 771702912 := by
  apply spherical_bound u hu Fcap3 105632719242147884089400211552167262204164939223239 771702912 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((391876 : ℝ) / 1565001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    have hscale : 0 ≤ (155715406022719511718750000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1649593132334448344776763179255585553656122767951439 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (7813729916452321479795582606289853720408495831250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (3908747047525444833921556347639712851272265625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (29235698732548926358785005891292377929687500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1268490215158872018375673931121826171875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (658094160701945439548492431640625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (81235910705924034118652343750000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap3]

noncomputable def Fcap4 (t : ℝ) : ℝ := (1227048555241884375000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((251001 : ℝ) / 1002001)) * (t^2 - ((238699 : ℝ) / 50000000))^2 * (t^2 - ((4327757 : ℝ) / 100000000))^2 * (t^2 - ((6120597 : ℝ) / 50000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (826806877268875194805072947233015251373791134403726173 : ℝ) + (12959116592134012893992321150058211131083527226709692323 : ℝ) * G2 t + (61435581013423179896936003384638848612303709536250000000 : ℝ) * G4 t + (30748948540589955587011526165046920351320312500000000000 : ℝ) * G6 t + (230087792364781453546586563608739453125000000000000000000 : ℝ) * G8 t + (9987143473152597814781898651123046875000000000000000000 : ℝ) * G10 t + (5183463331816160243225097656250000000000000000000000000 : ℝ) * G12 t + (640144796276092529296875000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((501 : ℝ) / 1001)) : N ≤ 776651558 := by
  apply spherical_bound u hu Fcap4 826806877268875194805072947233015251373791134403726173 776651558 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((251001 : ℝ) / 1002001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    have hscale : 0 ≤ (1227048555241884375000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (12959116592134012893992321150058211131083527226709692323 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (61435581013423179896936003384638848612303709536250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (30748948540589955587011526165046920351320312500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (230087792364781453546586563608739453125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (9987143473152597814781898651123046875000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (5183463331816160243225097656250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (640144796276092529296875000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap4]

noncomputable def Fcap5 (t : ℝ) : ℝ := (33245846110717865625000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1570009 : ℝ) / 6265009)) * (t^2 - ((119397 : ℝ) / 25000000))^2 * (t^2 - ((4329483 : ℝ) / 100000000))^2 * (t^2 - ((12249579 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (22250042873150622710062817869135332486782127676069502947 : ℝ) + (350027336101815800606777540625996215468951543262629892797 : ℝ) * G2 t + (1660709659193888042588657284838164044444384307100937500000 : ℝ) * G4 t + (831607989605079336079571666979671927641991210937500000000 : ℝ) * G6 t + (6225457023774680011932736715123389746093750000000000000000 : ℝ) * G8 t + (270339555682458326508452587585449218750000000000000000000 : ℝ) * G10 t + (140374261583630565719604492187500000000000000000000000000 : ℝ) * G12 t + (17344183565235137939453125000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1253 : ℝ) / 2503)) : N ≤ 781658187 := by
  apply spherical_bound u hu Fcap5 22250042873150622710062817869135332486782127676069502947 781658187 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1570009 : ℝ) / 6265009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    have hscale : 0 ≤ (33245846110717865625000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (350027336101815800606777540625996215468951543262629892797 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1660709659193888042588657284838164044444384307100937500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (831607989605079336079571666979671927641991210937500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6225457023774680011932736715123389746093750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (270339555682458326508452587585449218750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (140374261583630565719604492187500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (17344183565235137939453125000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap5]

noncomputable def Fcap6 (t : ℝ) : ℝ := (1596438232172671387500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6285049 : ℝ) / 25070049)) * (t^2 - ((238889 : ℝ) / 50000000))^2 * (t^2 - ((4333293 : ℝ) / 100000000))^2 * (t^2 - ((12257967 : ℝ) / 100000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (1061115677023146031496871035994185153567906473874642664041 : ℝ) + (16754640405923076674437354021614155940681454855031406593591 : ℝ) * G2 t + (79552572618591976786009742265223534518133230419583125000000 : ℝ) * G4 t + (39855821035415845735749166169038486648908894531250000000000 : ℝ) * G6 t + (298495149482419137097193778814078846875000000000000000000000 : ℝ) * G8 t + (12968011409826496004041736898193359375000000000000000000000 : ℝ) * G10 t + (6736983950882664051745605468750000000000000000000000000000 : ℝ) * G12 t + (832853453545761108398437500000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2507 : ℝ) / 5007)) : N ≤ 786724309 := by
  apply spherical_bound u hu Fcap6 1061115677023146031496871035994185153567906473874642664041 786724309 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6285049 : ℝ) / 25070049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    have hscale : 0 ≤ (1596438232172671387500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (16754640405923076674437354021614155940681454855031406593591 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (79552572618591976786009742265223534518133230419583125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (39855821035415845735749166169038486648908894531250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (298495149482419137097193778814078846875000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12968011409826496004041736898193359375000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6736983950882664051745605468750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (832853453545761108398437500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap6]

noncomputable def Fcap7 (t : ℝ) : ℝ := (779822255072798437500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((393129 : ℝ) / 1567504)) * (t^2 - ((477969 : ℝ) / 100000000))^2 * (t^2 - ((271069 : ℝ) / 6250000))^2 * (t^2 - ((12262849 : ℝ) / 100000000))^2
lemma Fcap7_expand (t : ℝ) : Fcap7 t = (514805302121457935163797115706657015654941611280901313 : ℝ) + (8159300121354660552578386166511658704878266865662890088 : ℝ) * G2 t + (38774261961546586487049699483430107209002611044687500000 : ℝ) * G4 t + (19436254638664950916804246323117814370041503906250000000 : ℝ) * G6 t + (145628132069697443942881195975761474609375000000000000000 : ℝ) * G8 t + (6329266430122797974040314483642578125000000000000000000 : ℝ) * G10 t + (3289424743805654512023925781250000000000000000000000000 : ℝ) * G12 t + (406829180860519409179687500000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap7 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap7 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((627 : ℝ) / 1252)) : N ≤ 791850725 := by
  apply spherical_bound u hu Fcap7 514805302121457935163797115706657015654941611280901313 791850725 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((393129 : ℝ) / 1567504) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap7
    have hscale : 0 ≤ (779822255072798437500000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap7_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (8159300121354660552578386166511658704878266865662890088 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (38774261961546586487049699483430107209002611044687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (19436254638664950916804246323117814370041503906250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (145628132069697443942881195975761474609375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (6329266430122797974040314483642578125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (3289424743805654512023925781250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (406829180860519409179687500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap7]

noncomputable def Fcap8 (t : ℝ) : ℝ := (3994284629909292468750000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6295081 : ℝ) / 25090081)) * (t^2 - ((119713 : ℝ) / 25000000))^2 * (t^2 - ((433883 : ℝ) / 10000000))^2 * (t^2 - ((12271239 : ℝ) / 100000000))^2
lemma Fcap8_expand (t : ℝ) : Fcap8 t = (2618701773882518267867692709043398290910509340551885849 : ℝ) + (41661356399935520629451422319964520328864826438870425799 : ℝ) * G2 t + (198137851551253288530421252837098378513486285339187500000 : ℝ) * G4 t + (99369227194338150583747998110624002589700664062500000000 : ℝ) * G6 t + (744859903224778903163294653288814903320312500000000000000 : ℝ) * G8 t + (32387379268861714770042058818054199218750000000000000000 : ℝ) * G10 t + (16840127336160057929214477539062500000000000000000000000 : ℝ) * G12 t + (2083797344252586364746093750000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap8 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap8 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2509 : ℝ) / 5009)) : N ≤ 797038603 := by
  apply spherical_bound u hu Fcap8 2618701773882518267867692709043398290910509340551885849 797038603 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6295081 : ℝ) / 25090081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap8
    have hscale : 0 ≤ (3994284629909292468750000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap8_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (41661356399935520629451422319964520328864826438870425799 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (198137851551253288530421252837098378513486285339187500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (99369227194338150583747998110624002589700664062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (744859903224778903163294653288814903320312500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (32387379268861714770042058818054199218750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (16840127336160057929214477539062500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2083797344252586364746093750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap8]

noncomputable def Fcap9 (t : ℝ) : ℝ := (998969908060342968750000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((63001 : ℝ) / 251001)) * (t^2 - ((239521 : ℝ) / 50000000))^2 * (t^2 - ((1085661 : ℝ) / 25000000))^2 * (t^2 - ((12276121 : ℝ) / 100000000))^2
lemma Fcap9_expand (t : ℝ) : Fcap9 t = (650437266771525669283179877213728638292297225808563089 : ℝ) + (10387671983946403952705665037983903376780446915240215039 : ℝ) * G2 t + (49445358108088098984901760591804963616676803559687500000 : ℝ) * G4 t + (24810869867192768514445357943674976177977539062500000000 : ℝ) * G6 t + (186059594366151322094680066322410327148437500000000000000 : ℝ) * G8 t + (8093295460512101644534260063171386718750000000000000000 : ℝ) * G10 t + (4209878167630240838241577148437500000000000000000000000 : ℝ) * G12 t + (521157362151145935058593750000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap9 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap9 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((251 : ℝ) / 501)) : N ≤ 802289084 := by
  apply spherical_bound u hu Fcap9 650437266771525669283179877213728638292297225808563089 802289084 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((63001 : ℝ) / 251001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap9
    have hscale : 0 ≤ (998969908060342968750000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap9_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (10387671983946403952705665037983903376780446915240215039 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (49445358108088098984901760591804963616676803559687500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (24810869867192768514445357943674976177977539062500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (186059594366151322094680066322410327148437500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (8093295460512101644534260063171386718750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4209878167630240838241577148437500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (521157362151145935058593750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap9]

noncomputable def Fcap10 (t : ℝ) : ℝ := (1598989981187586487500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6305121 : ℝ) / 25110121)) * (t^2 - ((479233 : ℝ) / 100000000))^2 * (t^2 - ((4344371 : ℝ) / 100000000))^2 * (t^2 - ((6142257 : ℝ) / 50000000))^2
lemma Fcap10_expand (t : ℝ) : Fcap10 t = (1033887306185048213295035673905595746301107290053629884769 : ℝ) + (16575087972103899482833810553866487445821750817177018670719 : ℝ) * G2 t + (78961319374669312640644022181717685348512997296223125000000 : ℝ) * G4 t + (39641157373649684907920337168701735255562425781250000000000 : ℝ) * G6 t + (297403473186801092360692333518626151562500000000000000000000 : ℝ) * G8 t + (12942267336375106674906667884521484375000000000000000000000 : ℝ) * G10 t + (6735256012908991294079589843750000000000000000000000000000 : ℝ) * G12 t + (834184687624740600585937500000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap10 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap10 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2511 : ℝ) / 5011)) : N ≤ 807603351 := by
  apply spherical_bound u hu Fcap10 1033887306185048213295035673905595746301107290053629884769 807603351 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6305121 : ℝ) / 25110121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap10
    have hscale : 0 ≤ (1598989981187586487500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap10_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (16575087972103899482833810553866487445821750817177018670719 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (78961319374669312640644022181717685348512997296223125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (39641157373649684907920337168701735255562425781250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (297403473186801092360692333518626151562500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (12942267336375106674906667884521484375000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (6735256012908991294079589843750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (834184687624740600585937500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap10]

noncomputable def Fcap11 (t : ℝ) : ℝ := (15996282368368302000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((394384 : ℝ) / 1570009)) * (t^2 - ((479423 : ℝ) / 100000000))^2 * (t^2 - ((4348187 : ℝ) / 100000000))^2 * (t^2 - ((2457879 : ℝ) / 20000000))^2
lemma Fcap11_expand (t : ℝ) : Fcap11 t = (10271192517905040105369528483845655707778358954955498191 : ℝ) + (165309449928229257547865118039014115153994704199456978991 : ℝ) * G2 t + (788190675536061859245996948495961998585326459803250000000 : ℝ) * G4 t + (395909320032769444535149671191270171485851875000000000000 : ℝ) * G6 t + (2971550033926769563099684246058864062500000000000000000000 : ℝ) * G8 t + (129365838327253949122565780566406250000000000000000000000 : ℝ) * G10 t + (67350066230335062700195312500000000000000000000000000000 : ℝ) * G12 t + (8345176622497558593750000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap11 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap11 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((628 : ℝ) / 1253)) : N ≤ 812982617 := by
  apply spherical_bound u hu Fcap11 10271192517905040105369528483845655707778358954955498191 812982617 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((394384 : ℝ) / 1570009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap11
    have hscale : 0 ≤ (15996282368368302000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap11_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (165309449928229257547865118039014115153994704199456978991 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (788190675536061859245996948495961998585326459803250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (395909320032769444535149671191270171485851875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2971550033926769563099684246058864062500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (129365838327253949122565780566406250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (67350066230335062700195312500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (8345176622497558593750000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap11]

noncomputable def Fcap12 (t : ℝ) : ℝ := (5334222066147599625000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6315169 : ℝ) / 25130169)) * (t^2 - ((120077 : ℝ) / 25000000))^2 * (t^2 - ((870401 : ℝ) / 20000000))^2 * (t^2 - ((12297791 : ℝ) / 100000000))^2
lemma Fcap12_expand (t : ℝ) : Fcap12 t = (3400872683281603657957910092447093021320321438700783003 : ℝ) + (54947880017637790556878238598570199217647314710696315653 : ℝ) * G2 t + (262186247939775302160949886152226090892643817787437500000 : ℝ) * G4 t + (131761389906315400971249024241695554358501523437500000000 : ℝ) * G6 t + (989394144706745174892132962689145320312500000000000000000 : ℝ) * G8 t + (43092956329917769952525889440917968750000000000000000000 : ℝ) * G10 t + (22446211592885933740722656250000000000000000000000000000 : ℝ) * G12 t + (2782835677722930908203125000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap12 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap12 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2513 : ℝ) / 5013)) : N ≤ 818427821 := by
  apply spherical_bound u hu Fcap12 3400872683281603657957910092447093021320321438700783003 818427821 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6315169 : ℝ) / 25130169) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap12
    have hscale : 0 ≤ (5334222066147599625000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap12_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (54947880017637790556878238598570199217647314710696315653 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (262186247939775302160949886152226090892643817787437500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (131761389906315400971249024241695554358501523437500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (989394144706745174892132962689145320312500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (43092956329917769952525889440917968750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (22446211592885933740722656250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2782835677722930908203125000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap12]

noncomputable def Fcap13 (t : ℝ) : ℝ := (33352190212706990625000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1580049 : ℝ) / 6285049)) * (t^2 - ((480499 : ℝ) / 100000000))^2 * (t^2 - ((1088433 : ℝ) / 25000000))^2 * (t^2 - ((12306189 : ℝ) / 100000000))^2
lemma Fcap13_expand (t : ℝ) : Fcap13 t = (21113960255401200454850422983462574066320567300497381203 : ℝ) + (342487348927628483018791262490015700832589484224731823853 : ℝ) * G2 t + (1635525081986343328067857079161150510555841545012187500000 : ℝ) * G4 t + (822339992267496727771218802754933160486795898437500000000 : ℝ) * G6 t + (6177637363734294628894575036949008984375000000000000000000 : ℝ) * G8 t + (269184828640895764995678067321777343750000000000000000000 : ℝ) * G10 t + (140277244499864435028076171875000000000000000000000000000 : ℝ) * G12 t + (17399662725543975830078125000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap13 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap13 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1257 : ℝ) / 2507)) : N ≤ 823940679 := by
  apply spherical_bound u hu Fcap13 21113960255401200454850422983462574066320567300497381203 823940679 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1580049 : ℝ) / 6285049) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap13
    have hscale : 0 ≤ (33352190212706990625000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap13_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (342487348927628483018791262490015700832589484224731823853 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1635525081986343328067857079161150510555841545012187500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (822339992267496727771218802754933160486795898437500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (6177637363734294628894575036949008984375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (269184828640895764995678067321777343750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (140277244499864435028076171875000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (17399662725543975830078125000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap13]

noncomputable def Fcap14 (t : ℝ) : ℝ := (10009648549586232421875000000000000000000000000000000000000000 : ℝ) * (t^2 - ((253009 : ℝ) / 1006009)) * (t^2 - ((480689 : ℝ) / 100000000))^2 * (t^2 - ((272347 : ℝ) / 6250000))^2 * (t^2 - ((1231107 : ℝ) / 10000000))^2
lemma Fcap14_expand (t : ℝ) : Fcap14 t = (6292014324507891427114793415626237921897183156687761 : ℝ) + (102471555221205367947369636453289195260419791856878311 : ℝ) * G2 t + (489771597638752549236023094677359336893889995984375000 : ℝ) * G4 t + (246388818361408588349577384269073591719367675781250000 : ℝ) * G6 t + (1851739580905760571129557402198011413574218750000000000 : ℝ) * G8 t + (80719876002397305355674648571014404296875000000000000 : ℝ) * G10 t + (42081576438371525908470153808593750000000000000000000 : ℝ) * G12 t + (5221981154859066009521484375000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap14 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap14 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((503 : ℝ) / 1003)) : N ≤ 829521920 := by
  apply spherical_bound u hu Fcap14 6292014324507891427114793415626237921897183156687761 829521920 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((253009 : ℝ) / 1006009) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap14
    have hscale : 0 ≤ (10009648549586232421875000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap14_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (102471555221205367947369636453289195260419791856878311 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (489771597638752549236023094677359336893889995984375000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (246388818361408588349577384269073591719367675781250000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1851739580905760571129557402198011413574218750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (80719876002397305355674648571014404296875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (42081576438371525908470153808593750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (5221981154859066009521484375000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap14]

noncomputable def Fcap15 (t : ℝ) : ℝ := (48894730621822045898437500000000000000000000000000000000 : ℝ) * (t^2 - ((395641 : ℝ) / 1572516)) * (t^2 - ((6011 : ℝ) / 1250000))^2 * (t^2 - ((54491 : ℝ) / 1250000))^2 * (t^2 - ((1231947 : ℝ) / 10000000))^2
lemma Fcap15_expand (t : ℝ) : Fcap15 t = (30515864405352509035134672920408402087901058183 : ℝ) + (498981114820440398137097472562899616220602252958 : ℝ) * G2 t + (2386875855698757236392095839043847540689312500000 : ℝ) * G4 t + (1201361006959526239253094161576983291015625000000 : ℝ) * G6 t + (9032800700113928401701131358068847656250000000000 : ℝ) * G8 t + (393925739216400190402326464653015136718750000000 : ℝ) * G10 t + (205459359547895923018455505371093750000000000000 : ℝ) * G12 t + (25508124547451734542846679687500000000000000000 : ℝ) * G14 t := by
  unfold Fcap15 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap15 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((629 : ℝ) / 1254)) : N ≤ 835173502 := by
  apply spherical_bound u hu Fcap15 30515864405352509035134672920408402087901058183 835173502 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((395641 : ℝ) / 1572516) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap15
    have hscale : 0 ≤ (48894730621822045898437500000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap15_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (498981114820440398137097472562899616220602252958 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (2386875855698757236392095839043847540689312500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1201361006959526239253094161576983291015625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (9032800700113928401701131358068847656250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (393925739216400190402326464653015136718750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (205459359547895923018455505371093750000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (25508124547451734542846679687500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap15]

noncomputable def Fcap16 (t : ℝ) : ℝ := (534273808485379462500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6335289 : ℝ) / 25170289)) * (t^2 - ((481767 : ℝ) / 100000000))^2 * (t^2 - ((2181551 : ℝ) / 50000000))^2 * (t^2 - ((12324351 : ℝ) / 100000000))^2
lemma Fcap16_expand (t : ℝ) : Fcap16 t = (331065003132424299109628484415134999873120643689457264923 : ℝ) + (5435476913602924424813419039060067326006587020062937193573 : ℝ) * G2 t + (26022935694158521773311273179103918887545111074893125000000 : ℝ) * G4 t + (13104908818609543075592525454340641575394058593750000000000 : ℝ) * G6 t + (98576071959800869692611706498053253515625000000000000000000 : ℝ) * G8 t + (4300690925470066047383611436767578125000000000000000000000 : ℝ) * G10 t + (2244028391693290088745117187500000000000000000000000000000 : ℝ) * G12 t + (278727844002151489257812500000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap16 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap16 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2517 : ℝ) / 5017)) : N ≤ 840896001 := by
  apply spherical_bound u hu Fcap16 331065003132424299109628484415134999873120643689457264923 840896001 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6335289 : ℝ) / 25170289) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap16
    have hscale : 0 ≤ (534273808485379462500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap16_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5435476913602924424813419039060067326006587020062937193573 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (26022935694158521773311273179103918887545111074893125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (13104908818609543075592525454340641575394058593750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (98576071959800869692611706498053253515625000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4300690925470066047383611436767578125000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2244028391693290088745117187500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (278727844002151489257812500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap16]

noncomputable def Fcap17 (t : ℝ) : ℝ := (100216277828413621875000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((1585081 : ℝ) / 6295081)) * (t^2 - ((481957 : ℝ) / 100000000))^2 * (t^2 - ((2183463 : ℝ) / 50000000))^2 * (t^2 - ((6166377 : ℝ) / 50000000))^2
lemma Fcap17_expand (t : ℝ) : Fcap17 t = (61649177224264925692821211097125753134121218651668767841 : ℝ) + (1016288071592321124319844328791829633450102695743835137391 : ℝ) * G2 t + (4869348155891381431411983009942309722592293253001250000000 : ℝ) * G4 t + (2453368602121752585437966942908027123462164062500000000000 : ℝ) * G6 t + (18462648370561805578402762617651458203125000000000000000000 : ℝ) * G8 t + (805859212419838492585041810150146484375000000000000000000 : ℝ) * G10 t + (420692271662289879231262207031250000000000000000000000000 : ℝ) * G12 t + (52282306580257415771484375000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap17 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap17 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1259 : ℝ) / 2509)) : N ≤ 846691465 := by
  apply spherical_bound u hu Fcap17 61649177224264925692821211097125753134121218651668767841 846691465 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1585081 : ℝ) / 6295081) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap17
    have hscale : 0 ≤ (100216277828413621875000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap17_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (1016288071592321124319844328791829633450102695743835137391 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4869348155891381431411983009942309722592293253001250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2453368602121752585437966942908027123462164062500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (18462648370561805578402762617651458203125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (805859212419838492585041810150146484375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (420692271662289879231262207031250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (52282306580257415771484375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap17]

noncomputable def Fcap18 (t : ℝ) : ℝ := (25064056131426616992187500000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6345361 : ℝ) / 25190361)) * (t^2 - ((120537 : ℝ) / 25000000))^2 * (t^2 - ((2184327 : ℝ) / 50000000))^2 * (t^2 - ((6168817 : ℝ) / 50000000))^2
lemma Fcap18_expand (t : ℝ) : Fcap18 t = (15307934712714626686930891644489362983506726869588288681 : ℝ) + (253406845425309888526223446991329734619626566824828550231 : ℝ) * G2 t + (1215277346909311788419903454910395341460366583714062500000 : ℝ) * G4 t + (612638073625228929137751876944623111681911132812500000000 : ℝ) * G6 t + (4612325677936678594091401029099297949218750000000000000000 : ℝ) * G8 t + (201395995604833858500804965744018554687500000000000000000 : ℝ) * G10 t + (105175908439793446388626098632812500000000000000000000000 : ℝ) * G12 t + (13075786640685796737670898437500000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap18 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap18 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2519 : ℝ) / 5019)) : N ≤ 852560886 := by
  apply spherical_bound u hu Fcap18 15307934712714626686930891644489362983506726869588288681 852560886 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6345361 : ℝ) / 25190361) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap18
    have hscale : 0 ≤ (25064056131426616992187500000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap18_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (253406845425309888526223446991329734619626566824828550231 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1215277346909311788419903454910395341460366583714062500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (612638073625228929137751876944623111681911132812500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4612325677936678594091401029099297949218750000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (201395995604833858500804965744018554687500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (105175908439793446388626098632812500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (13075786640685796737670898437500000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap18]

noncomputable def Fcap19 (t : ℝ) : ℝ := (10029617918288718750000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((15876 : ℝ) / 63001)) * (t^2 - ((482339 : ℝ) / 100000000))^2 * (t^2 - ((4372481 : ℝ) / 100000000))^2 * (t^2 - ((308651 : ℝ) / 2500000))^2
lemma Fcap19_expand (t : ℝ) : Fcap19 t = (6080708150464038150272032502009261956663406699046959 : ℝ) + (101077279678970011533565126912079983174708163116211159 : ℝ) * G2 t + (485118130447685803116764073525568425446532925718750000 : ℝ) * G4 t + (244675600885498600779423085427943717450361328125000000 : ℝ) * G6 t + (1842894538212448438346197916288525390625000000000000000 : ℝ) * G8 t + (80506313368929848007801846313476562500000000000000000 : ℝ) * G10 t + (42064024413375887145996093750000000000000000000000000 : ℝ) * G12 t + (5232399069786071777343750000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap19 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap19 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((126 : ℝ) / 251)) : N ≤ 858505989 := by
  apply spherical_bound u hu Fcap19 6080708150464038150272032502009261956663406699046959 858505989 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((15876 : ℝ) / 63001) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap19
    have hscale : 0 ≤ (10029617918288718750000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap19_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (101077279678970011533565126912079983174708163116211159 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (485118130447685803116764073525568425446532925718750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (244675600885498600779423085427943717450361328125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1842894538212448438346197916288525390625000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (80506313368929848007801846313476562500000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (42064024413375887145996093750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (5232399069786071777343750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap19]

noncomputable def Fcap20 (t : ℝ) : ℝ := (6421513075197169950000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6355441 : ℝ) / 25210441)) * (t^2 - ((483227 : ℝ) / 100000000))^2 * (t^2 - ((4374209 : ℝ) / 100000000))^2 * (t^2 - ((12350919 : ℝ) / 100000000))^2
lemma Fcap20_expand (t : ℝ) : Fcap20 t = (3864931155096279693272597247201436712232624557947076523361 : ℝ) + (64518203543134214659887953054189685109409162878007602218911 : ℝ) * G2 t + (309937929198245793692860865245802840049184060149158750000000 : ℝ) * G4 t + (156406703538442646326883689319931796184015046875000000000000 : ℝ) * G6 t + (1178557162017589932112017670534561560937500000000000000000000 : ℝ) * G8 t + (51504856770335570801713212619628906250000000000000000000000 : ℝ) * G10 t + (26921099347799263627807617187500000000000000000000000000000 : ℝ) * G12 t + (3350069695079040527343750000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap20 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap20 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2521 : ℝ) / 5021)) : N ≤ 864528048 := by
  apply spherical_bound u hu Fcap20 3864931155096279693272597247201436712232624557947076523361 864528048 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6355441 : ℝ) / 25210441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap20
    have hscale : 0 ≤ (6421513075197169950000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap20_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (64518203543134214659887953054189685109409162878007602218911 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (309937929198245793692860865245802840049184060149158750000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (156406703538442646326883689319931796184015046875000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (1178557162017589932112017670534561560937500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (51504856770335570801713212619628906250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (26921099347799263627807617187500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (3350069695079040527343750000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap20]

noncomputable def Fcap21 (t : ℝ) : ℝ := (98023547243078366088867187500000000000000000000000000000000000 : ℝ) * (t^2 - ((1590121 : ℝ) / 6305121)) * (t^2 - ((241709 : ℝ) / 50000000))^2 * (t^2 - ((2189019 : ℝ) / 50000000))^2 * (t^2 - ((386229 : ℝ) / 3125000))^2
lemma Fcap21_expand (t : ℝ) : Fcap21 t = (58560307025597856170024713841273115646091621460854189 : ℝ) + (981691220144661196871416569345463705444255021284661139 : ℝ) * G2 t + (4719606618422540986862220329718750480803528102773437500 : ℝ) * G4 t + (2382875405276192005074582642576319085827713012695312500 : ℝ) * G6 t + (17963485218883436933084722082383255004882812500000000000 : ℝ) * G8 t + (785392690203813201828364545106887817382812500000000000 : ℝ) * G10 t + (410721164462779051566123962402343750000000000000000000 : ℝ) * G12 t + (51138370533194392919540405273437500000000000000000000 : ℝ) * G14 t := by
  unfold Fcap21 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap21 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((1261 : ℝ) / 2511)) : N ≤ 870628627 := by
  apply spherical_bound u hu Fcap21 58560307025597856170024713841273115646091621460854189 870628627 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((1590121 : ℝ) / 6305121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap21
    have hscale : 0 ≤ (98023547243078366088867187500000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap21_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (981691220144661196871416569345463705444255021284661139 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (4719606618422540986862220329718750480803528102773437500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2382875405276192005074582642576319085827713012695312500 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (17963485218883436933084722082383255004882812500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (785392690203813201828364545106887817382812500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (410721164462779051566123962402343750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (51138370533194392919540405273437500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap21]

noncomputable def Fcap22 (t : ℝ) : ℝ := (535552484873368462500000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((6365529 : ℝ) / 25230529)) * (t^2 - ((483609 : ℝ) / 100000000))^2 * (t^2 - ((2189883 : ℝ) / 50000000))^2 * (t^2 - ((12364207 : ℝ) / 100000000))^2
lemma Fcap22_expand (t : ℝ) : Fcap22 t = (317599021076248350813579620313292688677106179010487377907 : ℝ) + (5347225911142525012017886334823219226897349159016005915757 : ℝ) * G2 t + (25731592073273951040298326730063362789130548588793125000000 : ℝ) * G4 t + (12998699276445037392680184574144055836593058593750000000000 : ℝ) * G6 t + (98033475018016293670327678846498033593750000000000000000000 : ℝ) * G8 t + (4287820548928035637306188883056640625000000000000000000000 : ℝ) * G10 t + (2243143854816422068322753906250000000000000000000000000000 : ℝ) * G12 t + (279394922768020629882812500000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap22 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap22 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((2523 : ℝ) / 5023)) : N ≤ 876809443 := by
  apply spherical_bound u hu Fcap22 317599021076248350813579620313292688677106179010487377907 876809443 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((6365529 : ℝ) / 25230529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap22
    have hscale : 0 ≤ (535552484873368462500000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap22_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (5347225911142525012017886334823219226897349159016005915757 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (25731592073273951040298326730063362789130548588793125000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12998699276445037392680184574144055836593058593750000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (98033475018016293670327678846498033593750000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (4287820548928035637306188883056640625000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (2243143854816422068322753906250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (279394922768020629882812500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap22]

noncomputable def Fcap23 (t : ℝ) : ℝ := (5022803870524440000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((398161 : ℝ) / 1577536)) * (t^2 - ((2419 : ℝ) / 500000))^2 * (t^2 - ((4383597 : ℝ) / 100000000))^2 * (t^2 - ((12372619 : ℝ) / 100000000))^2
lemma Fcap23_expand (t : ℝ) : Fcap23 t = (2956343097220119486375765082254678089415435978242753 : ℝ) + (49988451614072452859982542188253864614588527586278528 : ℝ) * G2 t + (240739762902207393294408516420757273962459121650000000 : ℝ) * G4 t + (121673579386326967952336830980455607576962500000000000 : ℝ) * G6 t + (918046982552457206111899234006417500000000000000000000 : ℝ) * G8 t + (40172232207125210668263785156250000000000000000000000 : ℝ) * G10 t + (21026272801245938789062500000000000000000000000000000 : ℝ) * G12 t + (2620370438232421875000000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap23 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap23 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((631 : ℝ) / 1256)) : N ≤ 883071890 := by
  apply spherical_bound u hu Fcap23 2956343097220119486375765082254678089415435978242753 883071890 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((398161 : ℝ) / 1577536) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap23
    have hscale : 0 ≤ (5022803870524440000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap23_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (49988451614072452859982542188253864614588527586278528 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (240739762902207393294408516420757273962459121650000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (121673579386326967952336830980455607576962500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (918046982552457206111899234006417500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (40172232207125210668263785156250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (21026272801245938789062500000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (2620370438232421875000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap23]

noncomputable def Fcap24 (t : ℝ) : ℝ := (25726994397979875000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * (t^2 - ((48469 : ℝ) / 10000000))^2 * (t^2 - ((2192663 : ℝ) / 50000000))^2 * (t^2 - ((12377497 : ℝ) / 100000000))^2
lemma Fcap24_expand (t : ℝ) : Fcap24 t = (15029974240325810938834922645357967033550678057622809 : ℝ) + (255259493726005132361479472889639770564824199651070759 : ℝ) * G2 t + (1230446045609362140337094856662454477809557220250000000 : ℝ) * G4 t + (622228097308871870380546404933674221406562500000000000 : ℝ) * G6 t + (4696822489332476258365677621052078125000000000000000000 : ℝ) * G8 t + (205604941064883734836316546630859375000000000000000000 : ℝ) * G10 t + (107654904979260860412597656250000000000000000000000000 : ℝ) * G12 t + (13421638057708740234375000000000000000000000000000000 : ℝ) * G14 t := by
  unfold Fcap24 G2 G4 G6 G8 G10 G12 G14
  ring

theorem cap24 {N : ℕ} (u : Fin N → Fin 50 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 889417871 := by
  apply spherical_bound u hu Fcap24 15029974240325810938834922645357967033550678057622809 889417871 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap24
    have hscale : 0 ≤ (25726994397979875000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hscale hsq) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap24_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (255259493726005132361479472889639770564824199651070759 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1230446045609362140337094856662454477809557220250000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (622228097308871870380546404933674221406562500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (4696822489332476258365677621052078125000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (205604941064883734836316546630859375000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (107654904979260860412597656250000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (13421638057708740234375000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7]
  · norm_num [Fcap24]

end JointDZ.Dim50
