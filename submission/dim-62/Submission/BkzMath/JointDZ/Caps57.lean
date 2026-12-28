import Submission.BkzMath.JointDZ.Harmonic57
open scoped BigOperators
namespace JointDZ.D57
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem normalize_code {N : ℕ} {S : ℝ} (hS1 : 1 ≤ S) (hS2 : S ≤ 2)
    (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ S)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) :
    ∃ v : Fin N → Fin 57 → ℝ, (∀ i, ∑ a, (v i a)^2 = 1) ∧
      ∀ i j, i ≠ j → |∑ a, v i a*v j a| ≤ 1-1/(2*S) := by
  let sq (i : Fin N) := ∑ a, (u i a)^2
  let r (i : Fin N) := Real.sqrt (sq i)
  let R := Real.sqrt S
  have hr1 i : 1 ≤ r i := by
    dsimp [r,sq]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hn i).1
  have hr2 i : r i ≤ R := Real.sqrt_le_sqrt (hn i).2
  have hr_sq i : r i ^ 2 = sq i := Real.sq_sqrt (by dsimp [sq]; linarith [(hn i).1])
  have hR1 : 1 ≤ R := by dsimp [R]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  have hR2 : R^2 = S := Real.sq_sqrt (by linarith)
  let v : Fin N → Fin 57 → ℝ := fun i a => u i a / r i
  refine ⟨v, ?_, ?_⟩
  · intro i
    dsimp only [v]
    simp only [div_pow, ← Finset.sum_div, hr_sq]
    exact div_self (by dsimp [sq]; linarith [(hn i).1])
  · intro i j hij
    have hposi : 0 < r i := by linarith [hr1 i]
    have hposj : 0 < r j := by linarith [hr1 j]
    have hposR : 0 < R := by linarith
    let ip : ℝ := ∑ a, u i a * u j a
    have hminus : (∑ a, (u i a-u j a)^2) = sq i + sq j - 2*ip := by
      dsimp [sq,ip]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hplus : (∑ a, (u i a+u j a)^2) = sq i + sq j + 2*ip := by
      dsimp [sq,ip]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsep1 := (hsep i j hij).1
    have hsep2 := (hsep i j hij).2
    rw [hminus] at hsep1; rw [hplus] at hsep2
    have habs : 2 * |ip| ≤ sq i + sq j - 1 := by
      by_cases h : 0 ≤ ip
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg (lt_of_not_ge h)]; linarith
    have hdot : ∑ a, v i a * v j a = ip / (r i * r j) := by
      dsimp [v,ip]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, abs_div, abs_of_pos (mul_pos hposi hposj)]
    have hstep : |ip| / (r i*r j) ≤ (r i^2+r j^2-1)/(2*r i*r j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hr_sq, hr_sq]
      nlinarith [mul_nonneg (show 0 ≤ sq i+sq j-1-2*|ip| by linarith) (show 0 ≤ r i*r j by positivity)]
    have hstep1 : (r i^2+r j^2-1)/(2*r i*r j) ≤ (R^2+r j^2-1)/(2*R*r j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ r i*R+1-r j^2 := by
        have h := mul_le_mul (hr1 i) hR1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r i)
        nlinarith [hr_sq j, (hn j).2]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*r j by positivity) (sub_nonneg.mpr (hr2 i))) hprod]
    have hstep2 : (R^2+r j^2-1)/(2*R*r j) ≤ (R^2+R^2-1)/(2*R*R) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 ≤ r j*R+1-R^2 := by
        have h := mul_le_mul (hr1 j) hR1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ r j)
        nlinarith [hR2]
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*R by positivity) (sub_nonneg.mpr (hr2 j))) hprod]
    have heq : (R^2+R^2-1)/(2*R*R) = 1-1/(2*S) := by
      rw [show 2*R*R=2*R^2 by ring,hR2]
      field_simp [show S ≠ 0 by linarith]
      ring
    exact (hstep.trans (hstep1.trans hstep2)).trans_eq heq

lemma spherical_bound {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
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


noncomputable def Fcap0 (t : ℝ) : ℝ := (1133109664116621861125291062500000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((10201 : ℝ) / 40401)) * t^2 * (t^2 - ((696951 : ℝ) / 50000000))^2 * (t^2 - ((5719901 : ℝ) / 100000000))^2 * (t^2 - ((6683991 : ℝ) / 50000000))^2
lemma Fcap0_expand (t : ℝ) : Fcap0 t = (58887800168518161259315835486572509516803401944252458016860496 : ℝ) + (841214784696574491356250609274518467657344083953695743164961045 : ℝ) * G2 t + (1466703149628007785019757238332320211048185904991223365182700183 : ℝ) * G4 t + (12715067061543173305639485730997433232745049881029226810400000000 : ℝ) * G6 t + (22930399913971361073696255702283991020336532848065000000000000000 : ℝ) * G8 t + (425203217712783992801901386125578471628500000000000000000000000 : ℝ) * G10 t + (949544496396667072683769245876946250000000000000000000000000000 : ℝ) * G12 t + (222705420542892949624576250000000000000000000000000000000000000 : ℝ) * G14 t + (14527900649265412500000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap0 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap0 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((101 : ℝ) / 201)) : N ≤ 9329661980 := by
  apply spherical_bound u hu Fcap0 58887800168518161259315835486572509516803401944252458016860496 9329661980 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((10201 : ℝ) / 40401) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap0
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap0_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (841214784696574491356250609274518467657344083953695743164961045 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1466703149628007785019757238332320211048185904991223365182700183 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (12715067061543173305639485730997433232745049881029226810400000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (22930399913971361073696255702283991020336532848065000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (425203217712783992801901386125578471628500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (949544496396667072683769245876946250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (222705420542892949624576250000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (14527900649265412500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap0]

theorem raw_cap0 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((201 : ℝ) / 200))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 9329661980 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap0 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap1 (t : ℝ) : ℝ := (42911259278196862640075625000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((676 : ℝ) / 2601)) * t^2 * (t^2 - ((752937 : ℝ) / 50000000))^2 * (t^2 - ((608517 : ℝ) / 10000000))^2 * (t^2 - ((6987629 : ℝ) / 50000000))^2
lemma Fcap1_expand (t : ℝ) : Fcap1 t = (1393886444197703794740958887726846595463942000281074392613 : ℝ) + (24488122918456487062550374674289667431906152249211703958810 : ℝ) * G2 t + (45086473562671044334651304380690052207128015416747069855399 : ℝ) * G4 t + (405354820623519070193434098788305397987720336701310580000000 : ℝ) * G6 t + (754789233212285466771837990102427065542778500700000000000000 : ℝ) * G8 t + (14445956322324251224572187887459984180000000000000000000000 : ℝ) * G10 t + (33346732296642428302652592773350000000000000000000000000000 : ℝ) * G12 t + (8106574310908347141595000000000000000000000000000000000000 : ℝ) * G14 t + (550176678631125000000000000000000000000000000000000000000 : ℝ) * G16 t := by
  unfold Fcap1 G2 G4 G6 G8 G10 G12 G14 G16
  ring

theorem cap1 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((26 : ℝ) / 51)) : N ≤ 14426800269 := by
  apply spherical_bound u hu Fcap1 1393886444197703794740958887726846595463942000281074392613 14426800269 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((676 : ℝ) / 2601) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap1
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap1_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (24488122918456487062550374674289667431906152249211703958810 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (45086473562671044334651304380690052207128015416747069855399 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (405354820623519070193434098788305397987720336701310580000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (754789233212285466771837990102427065542778500700000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (14445956322324251224572187887459984180000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (33346732296642428302652592773350000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (8106574310908347141595000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (550176678631125000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8]
  · norm_num [Fcap1]

theorem raw_cap1 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((51 : ℝ) / 50))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 14426800269 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap1 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap2 (t : ℝ) : ℝ := (420042109106368345296263484375000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((121 : ℝ) / 441)) * (t^2 - ((13647 : ℝ) / 6250000))^2 * (t^2 - ((2271181 : ℝ) / 100000000))^2 * (t^2 - ((1427073 : ℝ) / 20000000))^2 * (t^2 - ((1526437 : ℝ) / 10000000))^2
lemma Fcap2_expand (t : ℝ) : Fcap2 t = (4390072714671137716686056129907082685907037410393475843680205946689813944 : ℝ) + (59269620613461578387885974202919777886361936416301810080379132224507024791 : ℝ) * G2 t + (109272773921352189316428135567130345524245993295592377046254813568192500000 : ℝ) * G4 t + (1036961579779893318429703890383206074842265743972950068787975504687500000000 : ℝ) * G6 t + (2111757767037089359526331950798081511774251742678467625281250000000000000000 : ℝ) * G8 t + (46021598360642307007290310633726822944594747211406250000000000000000000000 : ℝ) * G10 t + (128448732029240211047270651690669440691387500000000000000000000000000000000 : ℝ) * G12 t + (42160927758010745969962926474623125000000000000000000000000000000000000000 : ℝ) * G14 t + (5099715051873833707475250000000000000000000000000000000000000000000000000 : ℝ) * G16 t + (7555518414306646875000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap2 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap2 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((11 : ℝ) / 21)) : N ≤ 40880103763 := by
  apply spherical_bound u hu Fcap2 4390072714671137716686056129907082685907037410393475843680205946689813944 40880103763 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((121 : ℝ) / 441) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap2
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap2_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (59269620613461578387885974202919777886361936416301810080379132224507024791 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (109272773921352189316428135567130345524245993295592377046254813568192500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1036961579779893318429703890383206074842265743972950068787975504687500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2111757767037089359526331950798081511774251742678467625281250000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (46021598360642307007290310633726822944594747211406250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (128448732029240211047270651690669440691387500000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (42160927758010745969962926474623125000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (5099715051873833707475250000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (7555518414306646875000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap2]

theorem raw_cap2 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((21 : ℝ) / 20))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 40880103763 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap2 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap3 (t : ℝ) : ℝ := (2000861961524887006363688964843750000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((36 : ℝ) / 121)) * (t^2 - ((21773 : ℝ) / 6250000))^2 * (t^2 - ((785439 : ℝ) / 25000000))^2 * (t^2 - ((8771021 : ℝ) / 100000000))^2 * (t^2 - ((17405963 : ℝ) / 100000000))^2
lemma Fcap3_expand (t : ℝ) : Fcap3 t = (4735342006302217444821304443334533052611269708030227546694260580250279099 : ℝ) + (114325468338524181474506310519357247284393287698044518941631916113587754391 : ℝ) * G2 t + (245648984823763244392628862272518131796889338801908361998875704786087500000 : ℝ) * G4 t + (2588783669101054070584411191292027362013778465612156634262443867187500000000 : ℝ) * G6 t + (5789510250821259137280533428352724933162881660471610693359375000000000000000 : ℝ) * G8 t + (138537983763782242427945733246033584629827105297851562500000000000000000000 : ℝ) * G10 t + (426753995206771306424018218187161514453125000000000000000000000000000000000 : ℝ) * G12 t + (155942077472700578778520296994433593750000000000000000000000000000000000000 : ℝ) * G14 t + (21247280746891654067539062500000000000000000000000000000000000000000000000 : ℝ) * G16 t + (35990556820479980468750000000000000000000000000000000000000000000000000000 : ℝ) * G18 t := by
  unfold Fcap3 G2 G4 G6 G8 G10 G12 G14 G16 G18
  ring

theorem cap3 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((6 : ℝ) / 11)) : N ≤ 157001702725 := by
  apply spherical_bound u hu Fcap3 4735342006302217444821304443334533052611269708030227546694260580250279099 157001702725 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((36 : ℝ) / 121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap3
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap3_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (114325468338524181474506310519357247284393287698044518941631916113587754391 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (245648984823763244392628862272518131796889338801908361998875704786087500000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (2588783669101054070584411191292027362013778465612156634262443867187500000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (5789510250821259137280533428352724933162881660471610693359375000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (138537983763782242427945733246033584629827105297851562500000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (426753995206771306424018218187161514453125000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (155942077472700578778520296994433593750000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (21247280746891654067539062500000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (35990556820479980468750000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9]
  · norm_num [Fcap3]

theorem raw_cap3 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((11 : ℝ) / 10))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 157001702725 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap3 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap4 (t : ℝ) : ℝ := (3956980813226647177498263725625000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((169 : ℝ) / 529)) * t^2 * (t^2 - ((591663 : ℝ) / 50000000))^2 * (t^2 - ((2383591 : ℝ) / 50000000))^2 * (t^2 - ((10850699 : ℝ) / 100000000))^2 * (t^2 - ((19667779 : ℝ) / 100000000))^2
lemma Fcap4_expand (t : ℝ) : Fcap4 t = (2363725124402654703387783748233157648281722103587290325666030023856882857432512 : ℝ) + (41970428905313306273031627779053046171937236321213142551063673102263366334975045 : ℝ) * G2 t + (91419158200492176366345218563844983971922819526112055214369567591484962425847511 : ℝ) * G4 t + (1027098040989462760552663317200208338425530772465853314171143682691048403800000000 : ℝ) * G6 t + (2525826366694555155282780715095096747030056985397450208085932622995000000000000000 : ℝ) * G8 t + (68602948347746356832256745005265867817542951883684261227500000000000000000000000 : ℝ) * G10 t + (250012475009843635133362148838221044434739681494276250000000000000000000000000000 : ℝ) * G12 t + (115171832989867198020264941287365964297973500000000000000000000000000000000000000 : ℝ) * G14 t + (22207595268641491450083159875049375000000000000000000000000000000000000000000000 : ℝ) * G16 t + (70760649936265740432487415000000000000000000000000000000000000000000000000000000 : ℝ) * G18 t + (613951269315249875000000000000000000000000000000000000000000000000000000000000 : ℝ) * G20 t := by
  unfold Fcap4 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20
  ring

theorem cap4 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((13 : ℝ) / 23)) : N ≤ 517443541523 := by
  apply spherical_bound u hu Fcap4 2363725124402654703387783748233157648281722103587290325666030023856882857432512 517443541523 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((169 : ℝ) / 529) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap4
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap4_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (41970428905313306273031627779053046171937236321213142551063673102263366334975045 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (91419158200492176366345218563844983971922819526112055214369567591484962425847511 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (1027098040989462760552663317200208338425530772465853314171143682691048403800000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (2525826366694555155282780715095096747030056985397450208085932622995000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (68602948347746356832256745005265867817542951883684261227500000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (250012475009843635133362148838221044434739681494276250000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (115171832989867198020264941287365964297973500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (22207595268641491450083159875049375000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (70760649936265740432487415000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (613951269315249875000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]
  · norm_num [Fcap4]

theorem raw_cap4 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((23 : ℝ) / 20))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 517443541523 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap4 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap5 (t : ℝ) : ℝ := (1906082669408298368564635609859831250000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((961 : ℝ) / 2601)) * t^2 * (t^2 - ((89771 : ℝ) / 10000000))^2 * (t^2 - ((3669009 : ℝ) / 100000000))^2 * (t^2 - ((845807 : ℝ) / 10000000))^2 * (t^2 - ((384921 : ℝ) / 2500000))^2 * (t^2 - ((24679547 : ℝ) / 100000000))^2
lemma Fcap5_expand (t : ℝ) : Fcap5 t = (31655664547682536437242545312110668623109710016086687789893381541344722604739390357085117184 : ℝ) + (549819454511421276225702569347734600001156312917382731423891574483406254246167898748267927265 : ℝ) * G2 t + (1331169047862919532526132101657159774128278384514036966487588502132821929332940919819499270027 : ℝ) * G4 t + (17315734475661796538279253254740338643762551220899914925040645728612046893826112332317315000000 : ℝ) * G6 t + (51032979976293453076558149539765868626566938907953360605882553875427025538218718081250000000000 : ℝ) * G8 t + (1726878808330604120932840464760921202842214483409706937926895147096716395250000000000000000000 : ℝ) * G10 t + (8237595928776443596446928829615298276905535447468225649252309705086750000000000000000000000000 : ℝ) * G12 t + (5319094795802863689653746868664935259075121888767283643437815000000000000000000000000000000000 : ℝ) * G14 t + (1595173469016801250615238463163889369510038846258193162500000000000000000000000000000000000000 : ℝ) * G16 t + (9466354606043168447900725449839773147174053810000000000000000000000000000000000000000000000000 : ℝ) * G18 t + (228815052325395939386794456861254479250000000000000000000000000000000000000000000000000000000 : ℝ) * G20 t + (416548384925880019330313103000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * G22 t + (13735041577078998881250000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * G24 t := by
  unfold Fcap5 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20 G22 G24
  ring

theorem cap5 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((31 : ℝ) / 51)) : N ≤ 11774226188988 := by
  apply spherical_bound u hu Fcap5 31655664547682536437242545312110668623109710016086687789893381541344722604739390357085117184 11774226188988 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((961 : ℝ) / 2601) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap5
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap5_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (549819454511421276225702569347734600001156312917382731423891574483406254246167898748267927265 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (1331169047862919532526132101657159774128278384514036966487588502132821929332940919819499270027 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (17315734475661796538279253254740338643762551220899914925040645728612046893826112332317315000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (51032979976293453076558149539765868626566938907953360605882553875427025538218718081250000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (1726878808330604120932840464760921202842214483409706937926895147096716395250000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (8237595928776443596446928829615298276905535447468225649252309705086750000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (5319094795802863689653746868664935259075121888767283643437815000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1595173469016801250615238463163889369510038846258193162500000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (9466354606043168447900725449839773147174053810000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (228815052325395939386794456861254479250000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    have hg11 : 0 ≤ (416548384925880019330313103000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G22 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G22_nonneg u hu)
    have hg12 : 0 ≤ (13735041577078998881250000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G24 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G24_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12]
  · norm_num [Fcap5]

theorem raw_cap5 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((51 : ℝ) / 40))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 11774226188988 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap5 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

noncomputable def Fcap6 (t : ℝ) : ℝ := (6689370986980186754180254516089930725097656250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (t^2 - ((49 : ℝ) / 121)) * (t^2 - ((14539 : ℝ) / 6250000))^2 * (t^2 - ((2092077 : ℝ) / 100000000))^2 * (t^2 - ((2905237 : ℝ) / 50000000))^2 * (t^2 - ((355981 : ℝ) / 3125000))^2 * (t^2 - ((18865531 : ℝ) / 100000000))^2 * (t^2 - ((1134693 : ℝ) / 4000000))^2
lemma Fcap6_expand (t : ℝ) : Fcap6 t = (8410715707152721739137689773485954875865575749838543421594306750718066640861689948308010392775260062471952 : ℝ) + (182630473068066731468570114794049291553054106051587859887095978759417932821677600395401944995078307045873089 : ℝ) * G2 t + (495833441257551296825180090450144773837784845194139891829340919409755611972598120739659687391295902556750000 : ℝ) * G4 t + (7178479841047404237940242661778256130460265290467662831774676481974393580403389849474238887022160015625000000 : ℝ) * G6 t + (23688141116593657894679471643983311947487603578011551658656669807133188110005604168391986959960937500000000000 : ℝ) * G8 t + (908231266814764721433380117335972322077940263925762975148430899400094604074977196742553710937500000000000000 : ℝ) * G10 t + (4992077123114065355466756545782429711590841707882599313702337219850559857141955566406250000000000000000000000 : ℝ) * G12 t + (3799028558080830756191624429000233748640223327657504152690551328479043884277343750000000000000000000000000000 : ℝ) * G14 t + (1384794235815412808041581510342025094959898350673588924908791320800781250000000000000000000000000000000000000 : ℝ) * G16 t + (10439052376889849555048359229010781205591932268388415487670898437500000000000000000000000000000000000000000000 : ℝ) * G18 t + (343251001917838425794536450700178261902685986328125000000000000000000000000000000000000000000000000000000000 : ℝ) * G20 t + (960823448415163646273313674961267448883056640625000000000000000000000000000000000000000000000000000000000000 : ℝ) * G22 t + (65319368179832036385215396514892578125000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * G24 t + (1760532715397523616027832031250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * G26 t := by
  unfold Fcap6 G2 G4 G6 G8 G10 G12 G14 G16 G18 G20 G22 G24 G26
  ring

theorem cap6 {N : ℕ} (u : Fin N → Fin 57 → ℝ) (hu : ∀ i, ∑ a, u i a ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → |∑ a, u i a * u j a| ≤ ((7 : ℝ) / 11)) : N ≤ 106243511414835 := by
  apply spherical_bound u hu Fcap6 8410715707152721739137689773485954875865575749838543421594306750718066640861689948308010392775260062471952 106243511414835 (by norm_num)
  · intro i j hij
    have ht := hoff i j hij
    have hsq : (∑ a, u i a * u j a)^2 - ((49 : ℝ) / 121) ≤ 0 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ a, u i a * u j a)]
    unfold Fcap6
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)) (by positivity)
  · simp_rw [Fcap6_expand, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hg1 : 0 ≤ (182630473068066731468570114794049291553054106051587859887095978759417932821677600395401944995078307045873089 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G2 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G2_nonneg u hu)
    have hg2 : 0 ≤ (495833441257551296825180090450144773837784845194139891829340919409755611972598120739659687391295902556750000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G4 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G4_nonneg u hu)
    have hg3 : 0 ≤ (7178479841047404237940242661778256130460265290467662831774676481974393580403389849474238887022160015625000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G6 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G6_nonneg u hu)
    have hg4 : 0 ≤ (23688141116593657894679471643983311947487603578011551658656669807133188110005604168391986959960937500000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G8 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G8_nonneg u hu)
    have hg5 : 0 ≤ (908231266814764721433380117335972322077940263925762975148430899400094604074977196742553710937500000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G10 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G10_nonneg u hu)
    have hg6 : 0 ≤ (4992077123114065355466756545782429711590841707882599313702337219850559857141955566406250000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G12 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G12_nonneg u hu)
    have hg7 : 0 ≤ (3799028558080830756191624429000233748640223327657504152690551328479043884277343750000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G14 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G14_nonneg u hu)
    have hg8 : 0 ≤ (1384794235815412808041581510342025094959898350673588924908791320800781250000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G16 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G16_nonneg u hu)
    have hg9 : 0 ≤ (10439052376889849555048359229010781205591932268388415487670898437500000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G18 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G18_nonneg u hu)
    have hg10 : 0 ≤ (343251001917838425794536450700178261902685986328125000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G20 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G20_nonneg u hu)
    have hg11 : 0 ≤ (960823448415163646273313674961267448883056640625000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G22 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G22_nonneg u hu)
    have hg12 : 0 ≤ (65319368179832036385215396514892578125000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G24 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G24_nonneg u hu)
    have hg13 : 0 ≤ (1760532715397523616027832031250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, G26 (∑ a, u i a * u j a)) := mul_nonneg (by norm_num) (G26_nonneg u hu)
    linarith only [hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, hg11, hg12, hg13]
  · norm_num [Fcap6]

theorem raw_cap6 (N : ℕ) (u : Fin N → Fin 57 → ℝ)
    (hn : ∀ i, 1 ≤ ∑ a, (u i a)^2 ∧ (∑ a, (u i a)^2) ≤ ((11 : ℝ) / 8))
    (hs : ∀ i j, i ≠ j → 1 ≤ ∑ a, (u i a-u j a)^2 ∧ 1 ≤ ∑ a, (u i a+u j a)^2) : N ≤ 106243511414835 := by
  obtain ⟨v,hv,hcorr⟩ := normalize_code (by norm_num) (by norm_num) u hn hs
  apply cap6 v hv
  intro i j hij
  have h := hcorr i j hij
  norm_num at h ⊢
  exact h

end JointDZ.D57
