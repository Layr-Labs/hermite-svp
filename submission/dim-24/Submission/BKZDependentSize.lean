import Submission.BKZDependentMath
/-! Backward size reduction under positive earlier pivots, allowing a
dependent current row. Adapted from FPCholeskyMath (Apache-2.0). -/
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem dep_gsMuQ_rowUpdate {k : Nat} (B : Fin k → Fin k → Int)
    {i j l : Nat} (hji : j < i) (hik : i < k) (hli : l < i) (q : Int)
    (hp : ∀ t (ht : t < i), 0 < gsSqQ B t (by omega)) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    gsMuQ B' i l hik (by omega) =
      if j < l then gsMuQ B i l hik (by omega)
      else if l = j then gsMuQ B i j hik (by omega) - (q : ℚ)
      else gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega) := by
  intro B'
  have hb_eq : bStar B' l (by omega) = bStar B l (by omega) := bStar_rowUpdate_lt B hji hik hli q
  have hgs_pos : 0 < gsSqQ B l (by omega) := hp l hli
  have hrow_i : (fun r => (B' ⟨i, hik⟩ r : ℚ)) =
      fun r => (B ⟨i, hik⟩ r : ℚ) - (q : ℚ) * (B ⟨j, by omega⟩ r : ℚ) := by
    funext r; simp [B', rowUpdate]
  have hnum : gsDot (fun r => (B' ⟨i, hik⟩ r : ℚ)) (bStar B' l (by omega)) =
      gsDot (fun r => (B ⟨i, hik⟩ r : ℚ)) (bStar B l (by omega)) -
        (q : ℚ) * gsDot (fun r => (B ⟨j, by omega⟩ r : ℚ)) (bStar B l (by omega)) := by
    rw [hb_eq, hrow_i, gsDot_sub_left, gsDot_smul_left]
  unfold gsMuQ
  rw [hnum, hb_eq, sub_div, mul_div_assoc]
  by_cases hjl : j < l
  · simp only [hjl, ite_true]
    have hzero : gsDot (fun r => (B ⟨j, by omega⟩ r : ℚ)) (bStar B l (by omega)) = 0 := by
      have hrowj : (fun r => (B ⟨j, by omega⟩ r : ℚ)) =
          fun r => bStar B j (by omega) r +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) r := by
        funext r; exact row_eq_bStar_sum B (by omega) r
      rw [hrowj]
      have hadd : gsDot (fun r => bStar B j (by omega) r +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) r) (bStar B l (by omega)) =
          gsDot (bStar B j (by omega)) (bStar B l (by omega)) +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) *
              gsDot (bStar B t.val (by omega)) (bStar B l (by omega)) := by
        simp only [gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hadd, gsDot_comm, dep_orth B l (by omega) (fun u hu => hp u (by omega)) j hjl, zero_add]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [gsDot_comm, dep_orth B l (by omega) (fun u hu => hp u (by omega)) t.val (by omega), mul_zero]
    rw [hzero, zero_div, mul_zero, sub_zero]
  · simp only [hjl, ite_false]
    by_cases hlj : l = j
    · subst hlj
      simp only [ite_true]
      have hself : gsDot (fun r => (B ⟨l, by omega⟩ r : ℚ)) (bStar B l (by omega)) =
          gsDot (bStar B l (by omega)) (bStar B l (by omega)) := dep_gsR_self B (by omega) (fun t ht => hp t (by omega))
      unfold gsSqQ at hgs_pos
      rw [hself, div_self hgs_pos.ne', mul_one]
    · simp only [hlj, ite_false]

/-- Exact Gram-Schmidt orthogonal decomposition of `rowSqQ`:
`rowSqQ B a = gsSqQ B a + ∑_{l < a} (gsMuQ B a l)^2 * gsSqQ B l`. -/
theorem dep_rowSqQ_eq_gsSqQ_add_sum {k : Nat} (B : Fin k → Fin k → Int)
    {a : Nat} (ha : a < k)
    (hp : ∀ t (ht : t < a), 0 < gsSqQ B t (by omega)) :
    rowSqQ B a ha = gsSqQ B a ha +
      ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) := by
  have hrow : (fun r => (B ⟨a, ha⟩ r : ℚ)) =
      fun r => bStar B a ha r + ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B ha r
  have hsq : rowSqQ B a ha = gsDot (fun r => (B ⟨a, ha⟩ r : ℚ)) (fun r => (B ⟨a, ha⟩ r : ℚ)) := by
    simp [rowSqQ, gramMat, gsDot]
  rw [hsq]
  conv_lhs => arg 1; rw [hrow]
  have hsplit : gsDot (fun r => bStar B a ha r +
        ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * bStar B l.val (by omega) r)
      (fun r => (B ⟨a, ha⟩ r : ℚ)) =
      gsR B a a ha ha + ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * gsR B a l.val ha (by omega) := by
    simp only [gsDot, gsR, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, dep_gsR_self B ha hp]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gsR_eq_mu_mul_of_pos B ha (by omega) (hp l.val l.isLt)]; ring

/-- Any size-reduced row `a` has `rowSqQ B a ≤ (1 + a) * M_sq` whenever `∀ l < k, gsSqQ B l ≤ M_sq`. -/
theorem dep_rowSqQ_reduced_le {k : Nat} (B : Fin k → Fin k → Int)
    {a : Nat} (ha : a < k) {M_sq : ℚ} (_hM_nn : 0 ≤ M_sq)
    (hp : ∀ t (ht : t < a), 0 < gsSqQ B t (by omega))
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq)
    (hmu_a : ∀ l (hl : l < a), |gsMuQ B a l ha (by omega)| ≤ 501 / 1000) :
    rowSqQ B a ha ≤ (1 + (a : ℚ)) * M_sq := by
  rw [dep_rowSqQ_eq_gsSqQ_add_sum B ha hp]
  have hterm : ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin a, M_sq := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hmu_sq : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ 1 := by
      have h1 : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmu_a l.val l.isLt) 2
      linarith
    have hgl_nn : 0 ≤ gsSqQ B l.val (by omega) := (hp l.val l.isLt).le
    calc (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega)
        ≤ 1 * gsSqQ B l.val (by omega) := mul_le_mul_of_nonneg_right hmu_sq hgl_nn
      _ = gsSqQ B l.val (by omega) := one_mul _
      _ ≤ M_sq := hgs_le l.val (by omega)
  have hsum_const : ∑ _l : Fin a, M_sq = (a : ℚ) * M_sq := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha_le := hgs_le a ha
  linarith

theorem dep_size_reduce_step {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P : Nat} {alpha S1 : ℚ}
    (inv : DepCholeskyInv B0 MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P) (hS1 : 1 ≤ S1)
    (hP_unred : 7000 * (10 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1 ^ 2)
    (sri : FPSizeRedInv B0 B_cur MU MU_cur i (j + 1) P hi S1) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (48 / 25 : ℚ) ^ i * S1) ∧
    (∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 6 * (48 / 25 : ℚ) ^ i * S1 ^ 2) ∧
    FPSizeRedInv B0 B_next MU MU_next i j P hi S1 := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (6 / 5 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (6 / 5 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (6 / 5 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (6 / 5 : ℚ) ^ i := mul_le_mul hS1 h65 (by norm_num) (by linarith)
    dsimp only [U0]; linarith
  have hbstar_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t iht =>
      intro ht
      funext r
      conv_lhs => rw [bStar]
      conv_rhs => rw [bStar]
      dsimp only
      rw [congrFun (sri.hpref t ht) r]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu := iht u.val u.isLt (by omega)
      have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
        funext c; rw [congrFun (sri.hpref t ht) c]
      simp only [hu, hru]
  have hpcur : ∀ t (ht : t < i), 0 < gsSqQ B_cur t (by omega) := by
    intro t ht
    unfold gsSqQ
    rw [hbstar_same t ht]
    exact inv.hpos t ht
  have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B0 j l (by omega) (by omega) := by
    have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht
        funext r
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only
        rw [congrFun (sri.hpref t ht) r]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := iht u.val u.isLt (by omega)
        have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
          funext c; rw [congrFun (sri.hpref t ht) c]
        simp only [hu, hru]
    intro l hl
    unfold gsMuQ
    rw [hb_same l (by omega)]
    have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B0 ⟨j, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (sri.hpref j hji) r]
    rw [hrj]
  let m : Nat := i - (j + 1)
  have hm_eq : i - j = m + 1 := by omega
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 1 / 1000 := by
    intro l hl
    have hel := sri.herr l hl
    have h85_le : (8 / 5 : ℚ) ^ m - 1 ≤ (8 / 5 : ℚ) ^ m := by linarith
    have hm_l : (8 / 5 : ℚ) ^ m * (8 : ℚ) ^ l ≤ (8 : ℚ) ^ (i - 1) := by
      calc (8 / 5 : ℚ) ^ m * (8 : ℚ) ^ l
          ≤ (8 : ℚ) ^ m * (8 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (8 : ℚ) ^ (m + l) := (pow_add 8 m l).symm
        _ ≤ (8 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h8i : (8 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i ≤ (1 / 8 : ℚ) * (10 : ℚ) ^ i := by
      have h8split : (8 : ℚ) ^ i = 8 * (8 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h48 : (8 : ℚ) ^ i * (6 / 5 : ℚ) ^ i ≤ (10 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [h8split] at h48; linarith
    have hterm2 : (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        (5 / 2 : ℚ) * ((10 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      have hnn : (0 : ℚ) ≤ U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P) := by positivity
      calc (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P)
          = (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * (U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P)) := by ring
        _ ≤ (20 / 3 : ℚ) * (8 / 5 : ℚ) ^ m * (U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h85_le (by norm_num)) hnn
        _ = (20 / 3 : ℚ) * U0 * ((8 / 5 : ℚ) ^ m * (8 : ℚ) ^ l) / (2 : ℚ) ^ P := by ring
        _ ≤ (20 / 3 : ℚ) * (3 * S1 * (6 / 5 : ℚ) ^ i) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 20 / 3)
            exact mul_le_mul h1 hm_l (by positivity) (by positivity)
        _ = 20 * S1 * ((8 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
        _ ≤ 20 * S1 * ((1 / 8 : ℚ) * (10 : ℚ) ^ i) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            exact mul_le_mul_of_nonneg_left h8i (by positivity)
        _ = (5 / 2 : ℚ) * ((10 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
    have h10_l : (10 : ℚ) ^ l ≤ (10 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h10_i : (10 : ℚ) ^ i ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 4 * ((10 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 4 * ((10 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right h10_l (by linarith)
    have hbig : 7 * ((10 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have h10s : (10 : ℚ) ^ i * S1 ≤ (10 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10_i (by linarith)
      linarith [hP_unred]
    have h10nn : 0 ≤ (10 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hel, hterm1, hterm2, hbig]
  intro q B_next MU_next
  have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
    round_div_pow2_err (MU_cur j) hP1
  have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 501 / 1000 := by
    have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
      ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
    have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
        ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
    rw [heq] at htri
    rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
    linarith [herr_small j (by omega)]
  have hq_abs : |(q : ℚ)| ≤ (8 / 5 : ℚ) ^ m * U0 := by
    have hmag_j := sri.hmag j (by omega)
    have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
      have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rwa [sub_add_cancel, abs_sub_comm] at h
    linarith
  have hpow48 : (8 / 5 : ℚ) ^ m * U0 ≤ 3 * (48 / 25 : ℚ) ^ i * S1 := by
    have hm_le_i : (8 / 5 : ℚ) ^ m ≤ (8 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (8 / 5 : ℚ) ^ i * (6 / 5 : ℚ) ^ i = (48 / 25 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (8 / 5 : ℚ) ^ m * U0
        ≤ (8 / 5 : ℚ) ^ i * (3 * S1 * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul hm_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((8 / 5 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (48 / 25 : ℚ) ^ i * S1 := by rw [hprod]
  have hpow48_succ : (8 / 5 : ℚ) ^ (m + 1) * U0 ≤ 3 * (48 / 25 : ℚ) ^ i * S1 := by
    have hm1_le_i : (8 / 5 : ℚ) ^ (m + 1) ≤ (8 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (8 / 5 : ℚ) ^ i * (6 / 5 : ℚ) ^ i = (48 / 25 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (8 / 5 : ℚ) ^ (m + 1) * U0
        ≤ (8 / 5 : ℚ) ^ i * (3 * S1 * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul hm1_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((8 / 5 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (48 / 25 : ℚ) ^ i * S1 := by rw [hprod]
  have hb_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤
      S1 + (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
    intro c
    have hBc : (B_next ⟨i, hi⟩ c : ℚ) = (B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ) := by
      have hBj := congrFun (sri.hpref j hji) c
      simp only [B_next, rowUpdate, ite_true, hBj]; push_cast; rfl
    rw [hBc]
    have hBj_abs : |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ S1 :=
      entry_abs_le_of_rowSqQ B0 (by omega) (by linarith) (hrows_S1 j hji) c
    have htri : |(B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| ≤
        |(B_cur ⟨i, hi⟩ c : ℚ)| + |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| := by
      calc _ ≤ _ + |(q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| := abs_sub _ _
        _ = _ := by rw [abs_mul]
    have hqm : |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ ((8 / 5 : ℚ) ^ m * U0) * S1 :=
      mul_le_mul hq_abs hBj_abs (abs_nonneg _) (by positivity)
    have htele : S1 + (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * S1 + ((8 / 5 : ℚ) ^ m * U0) * S1 =
        S1 + (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
      rw [hm_eq, pow_succ]; ring
    linarith [htri, sri.hbnd c, hqm, htele]
  refine ⟨hq_abs.trans hpow48, ?_, ?_, ?_⟩
  · intro l hl
    have htri : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| + |gsMuQ B_cur i l hi (by omega)| := by
      have h := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        (gsMuQ B_cur i l hi (by omega))
      rwa [sub_add_cancel] at h
    have hml := sri.hmag l hl
    linarith [herr_small l hl, hpow48]
  · intro c
    have hc := hb_next_bnd c
    rw [hm_eq] at hc
    have h1 : (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (m + 1) - 1) * U0 * S1 ≤ 5 * (48 / 25 : ℚ) ^ i * S1 ^ 2 := by
      have hsub_le : (8 / 5 : ℚ) ^ (m + 1) - 1 ≤ (8 / 5 : ℚ) ^ (m + 1) := by linarith
      calc (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (m + 1) - 1) * U0 * S1
          = (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (m + 1) - 1) * (U0 * S1) := by ring
        _ ≤ (5 / 3 : ℚ) * (8 / 5 : ℚ) ^ (m + 1) * (U0 * S1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (by positivity)
        _ = (5 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (m + 1) * U0) * S1 := by ring
        _ ≤ (5 / 3 : ℚ) * (3 * (48 / 25 : ℚ) ^ i * S1) * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow48_succ (by norm_num)) (by linarith)
        _ = 5 * (48 / 25 : ℚ) ^ i * S1 ^ 2 := by ring
    have hS1_le : S1 ≤ (48 / 25 : ℚ) ^ i * S1 ^ 2 := by
      have h48ge1 : (1 : ℚ) ≤ (48 / 25 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      have hsq : S1 ≤ S1 ^ 2 := by nlinarith
      calc S1 = 1 * S1 := (one_mul S1).symm
        _ ≤ (48 / 25 : ℚ) ^ i * S1 ^ 2 := mul_le_mul h48ge1 hsq (by linarith) (by positivity)
    linarith
  · exact
    { hrem := by omega
      hlat := sameRowLat_trans (sameRowLat_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q).symm sri.hlat
      hdet := by rw [det_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q, sri.hdet]
      hpref := fun a ha => by
        have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        funext r
        simp only [B_next, rowUpdate, hne, ite_false]; exact congrFun (sri.hpref a ha) r
      hred := fun t ht1 ht2 => by
        have hmu_u := dep_gsMuQ_rowUpdate B_cur hji hi ht2 q hpcur
        dsimp only at hmu_u; rw [hmu_u]
        by_cases hjt : j < t
        · simp only [hjt, ite_true]; exact sri.hred t (by omega) ht2
        · have hteq : t = j := by omega
          subst hteq; simp only [lt_irrefl, ite_false, ite_true]; exact hq_diff
      hmag := fun l hl => by
        have hmu_u := dep_gsMuQ_rowUpdate B_cur hji hi (by omega : l < i) q hpcur
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hmu_jl := inv.hmu j l hji hl
        have hmag_l := sri.hmag l (by omega)
        have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| ≤
            |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hqmul : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ ((8 / 5 : ℚ) ^ m * U0) * (501 / 1000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (8 / 5 : ℚ) ^ (i - j) * U0 = (8 / 5 : ℚ) * ((8 / 5 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (8 / 5 : ℚ) ^ m * U0 := by positivity
        linarith [htri, hqmul, hmag_l, hstep_pow]
      herr := fun l hl => by
        have hmu_u := dep_gsMuQ_rowUpdate B_cur hji hi (by omega : l < i) q hpcur
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hMUn : MU_next l = MU_cur l - q * MU j l := by simp [MU_next, hl]
        rw [hMUn]
        have hdiff_eq : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
              (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)) =
            ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)) := by
          push_cast; ring
        rw [hdiff_eq]
        have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| ≤
            |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
              |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have herr_l := sri.herr l (by omega)
        have hmu_err := inv.hMU_err j l hji hl
        have hqmul : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
            ((8 / 5 : ℚ) ^ m * U0) * (4 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((8 / 5 : ℚ) ^ m * U0) * (4 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (i - j) - 1) * U0 * ((8 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
      hbnd := hb_next_bnd }

#print axioms dep_gsMuQ_rowUpdate
#print axioms dep_rowSqQ_eq_gsSqQ_add_sum
#print axioms dep_rowSqQ_reduced_le
#print axioms dep_size_reduce_step
end HermiteSVP.FP
