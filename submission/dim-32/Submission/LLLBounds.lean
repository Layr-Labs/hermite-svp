import Submission.LLLMathGen3

/-!
# Pure Quantitative Bounds for Exact Bareiss `delta`-LLL (`dim-8`, `delta = 99/100`)

All proofs work purely in exact `ℚ` and `Int` (no `Real.sqrt` needed):
1. Cauchy-Schwarz and projection norm monotonicity for `gsDot`.
2. Exact bordered-minor upper bound `(minorB G t r c)^2 ≤ (bD G t)^2 * ||B[r]||^2 * ||B[c]||^2`.
3. Pure-`ℚ` Lovász-chain `lll_sr` coefficient growth bound (`D_step = 9 * D`, `D_0 = 3`, so `D ≤ 3^15`).
4. Exact swap-count bound via `2 * 99^69 < 100^69` (`swaps ≤ 69 * 1092 = 75348` for `M0 ≤ 2^39, k ≤ 8`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Cauchy-Schwarz inequality on `Fin k → ℚ`. -/
theorem gsDot_sq_le {k : Nat} (u v : Fin k → ℚ) :
    gsDot u v ^ 2 ≤ gsDot u u * gsDot v v := by
  by_cases hu : gsDot u u = 0
  · have hu0 : ∀ r : Fin k, u r = 0 := by
      intro r
      have hnn : ∀ i : Fin k, 0 ≤ u i * u i := fun i => mul_self_nonneg _
      have hr : u r * u r ≤ ∑ i : Fin k, u i * u i :=
        Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ r)
      have : u r * u r = 0 := le_antisymm (by rw [gsDot] at hu; linarith) (hnn r)
      exact mul_self_eq_zero.mp this
    have : gsDot u v = 0 := Finset.sum_eq_zero fun r _ => by simp [hu0 r]
    simp [this, hu]
  · have hupos : 0 < gsDot u u := lt_of_le_of_ne (gsDot_self_nonneg u) (Ne.symm hu)
    let t : ℚ := gsDot u v / gsDot u u
    have hnn : 0 ≤ gsDot (fun r => v r - t * u r) (fun r => v r - t * u r) := gsDot_self_nonneg _
    have hexp : gsDot (fun r => v r - t * u r) (fun r => v r - t * u r) =
        gsDot v v - 2 * t * gsDot u v + t ^ 2 * gsDot u u := by
      have hterm : ∀ r : Fin k, (v r - t * u r) * (v r - t * u r) =
          v r * v r - (2 * t) * (u r * v r) + t ^ 2 * (u r * u r) := fun r => by ring
      simp only [gsDot, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp] at hnn
    have hsimp : gsDot u u * (gsDot v v - 2 * t * gsDot u v + t ^ 2 * gsDot u u) =
        gsDot u u * gsDot v v - gsDot u v ^ 2 := by
      dsimp only [t]; field_simp; ring
    have := mul_nonneg hupos.le hnn
    rw [hsimp] at this
    linarith

/-- Squared Euclidean row norm in `ℚ`. -/
noncomputable def rowSqQ {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) : ℚ :=
  gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (fun r => (B ⟨i, hi⟩ r : ℚ))

theorem rowSqQ_eq_sum {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : i < k) :
    rowSqQ B i hi = ∑ r : Fin k, (B ⟨i, hi⟩ r : ℚ) ^ 2 := by
  simp only [rowSqQ, gsDot, sq]

theorem rowSqQ_nonneg {k : Nat} (B : Fin k → Fin k → Int) {i : Nat} (hi : i < k) :
    0 ≤ rowSqQ B i hi := gsDot_self_nonneg _

theorem rowSqQ_eq_bStar_sum {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i : Nat} (hi : i < k) :
    rowSqQ B i hi =
      gsSqQ B i hi + ∑ l : Fin i, gsMuQ B i l.val hi (by omega) ^ 2 * gsSqQ B l.val (by omega) := by
  have h1 := qform_eq_sum_gs B hdet (fun t : Fin k => if t = ⟨i, hi⟩ then 1 else 0)
  have hlhs : (qform (gramMat B) (fun t : Fin k => if t = ⟨i, hi⟩ then 1 else 0) : ℚ) =
      rowSqQ B i hi := by
    simp only [qform, gramMat, Matrix.of_apply, rowSqQ, gsDot, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs] at h1
  rw [h1]
  have hsplit : ∑ j : Fin k, gsSqQ B j.val j.isLt *
      (((if j = ⟨i, hi⟩ then (1 : Int) else 0 : Int) : ℚ) +
        ∑ t ∈ Finset.Ioi j, ((if t = ⟨i, hi⟩ then (1 : Int) else 0 : Int) : ℚ) *
          gsMuQ B t.val j.val t.isLt j.isLt) ^ 2 =
      gsSqQ B i hi +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
          gsMuQ B i j.val hi j.isLt ^ 2 * gsSqQ B j.val j.isLt := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin k))]
    congr 1
    · have hzero : ∑ t ∈ Finset.Ioi (⟨i, hi⟩ : Fin k),
          (if t = ⟨i, hi⟩ then (1 : Int) else 0 : ℚ) * gsMuQ B t.val i t.isLt hi = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have : t ≠ ⟨i, hi⟩ := (Finset.mem_Ioi.mp ht).ne'
          simp [this]
      simp [hzero]
    · calc ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin k), gsSqQ B j.val j.isLt *
            (((if j = ⟨i, hi⟩ then (1 : Int) else 0 : Int) : ℚ) +
              ∑ t ∈ Finset.Ioi j, ((if t = ⟨i, hi⟩ then (1 : Int) else 0 : Int) : ℚ) *
                gsMuQ B t.val j.val t.isLt j.isLt) ^ 2
          = ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin k),
              if j.val < i then gsMuQ B i j.val hi j.isLt ^ 2 * gsSqQ B j.val j.isLt else 0 :=
            Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ ⟨i, hi⟩ := (Finset.mem_erase.mp hj).1
              have hnv : j.val ≠ i := fun h => hne (Fin.ext h)
              by_cases hlt : j.val < i
              · have hmem : (⟨i, hi⟩ : Fin k) ∈ Finset.Ioi j := Finset.mem_Ioi.mpr hlt
                have hs : ∑ t ∈ Finset.Ioi j,
                    ((if t = ⟨i, hi⟩ then (1 : Int) else 0 : Int) : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt =
                    gsMuQ B i j.val hi j.isLt := by
                  rw [Finset.sum_eq_single ⟨i, hi⟩]
                  · simp
                  · intro t _ htne; simp [htne]
                  · intro h; exact (h hmem).elim
                rw [if_neg hne, if_pos hlt, Int.cast_zero, zero_add, hs]
                ring
              · have hgt : i < j.val := by omega
                have hnotlt : ¬(j < ⟨i, hi⟩) := not_lt_of_ge hgt.le
                have hs : ∑ t ∈ Finset.Ioi j,
                    ((if t = ⟨i, hi⟩ then (1 : Int) else 0 : Int) : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt = 0 :=
                  Finset.sum_eq_zero fun t ht => by
                    have : t ≠ ⟨i, hi⟩ := fun h => by
                      have h1 : j < t := Finset.mem_Ioi.mp ht; rw [h] at h1
                      exact hnotlt h1
                    simp [this]
                rw [if_neg hne, if_neg hlt, hs, Int.cast_zero, zero_add, zero_pow (by decide), mul_zero]
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
              gsMuQ B i j.val hi j.isLt ^ 2 * gsSqQ B j.val j.isLt := by
            rw [← Finset.sum_filter]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
            exact ⟨fun h => h.2, fun h => ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, h⟩⟩
  rw [hsplit]
  congr 1
  refine (Finset.sum_nbij (fun l : Fin i => (⟨l.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_).symm
  · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
  · intro a _ b _ h; exact Fin.ext (congrArg (fun z : Fin k => z.val) h)
  · intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro _ _; rfl

/-- Projection norm monotonicity: `||proj_{>=m}(B[i])||^2 ≤ ||B[i]||^2`. -/
theorem gsDot_proj_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m i : Nat} (hm : m ≤ k) (hi : i < k) :
    let pi : Fin k → ℚ := fun r => (B ⟨i, hi⟩ r : ℚ) -
      ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r
    gsDot pi pi ≤ rowSqQ B i hi := by
  intro pi
  let s : Fin k → ℚ := fun r =>
    ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r
  have hpi_orth : gsDot pi s = 0 := by
    rw [gsDot_comm, gsDot_sum_left]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [gsDot_smul_left]
    have h0 : gsDot (bStar B l.val (by omega)) pi = 0 := by
      rw [gsDot_comm]
      dsimp only [pi]
      rw [gsDot_sub_left, gsDot_sum_left]
      have hs : ∑ t : Fin m, gsDot (fun r => gsMuQ B i t.val hi (by omega) * bStar B t.val (by omega) r)
          (bStar B l.val (by omega)) = gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B l.val (by omega)) := by
        rw [Finset.sum_eq_single l]
        · rw [gsDot_smul_left, gsMuQ]
          have hne : gsDot (bStar B l.val (by omega)) (bStar B l.val (by omega)) ≠ 0 :=
            (bStar_props B hdet l.val (by omega)).2.1.ne'
          field_simp
        · intro t _ hne
          rw [gsDot_smul_left]
          have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne htv with hlt | hgt
          · rw [gsDot_comm, (bStar_props B hdet l.val (by omega)).1 t.val hlt, mul_zero]
          · rw [(bStar_props B hdet t.val (by omega)).1 l.val hgt, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs, sub_self]
    rw [h0, mul_zero]
  have hbi_eq : rowSqQ B i hi = gsDot pi pi + gsDot s s := by
    have hadd : (fun r => (B ⟨i, hi⟩ r : ℚ)) = fun r => pi r + s r := by
      funext r; simp [pi, s]
    have : gsDot (fun r => pi r + s r) (fun r => pi r + s r) =
        gsDot pi pi + 2 * gsDot pi s + gsDot s s := by
      have hg : ∀ a b c : Fin k → ℚ, gsDot (fun r => a r + b r) c = gsDot a c + gsDot b c := by
        intro a b c; simp only [gsDot, add_mul, Finset.sum_add_distrib]
      rw [hg, gsDot_comm pi, gsDot_comm s, hg, hg, gsDot_comm s pi]
      ring
    rw [rowSqQ, hadd, this, hpi_orth]; ring
  linarith [gsDot_self_nonneg s]

/-- `minorB G m r c = 0` whenever `r < m` (duplicate row in `borderSub`). -/
theorem minorB_eq_zero_of_lt_left {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    {m r c : Nat} (hm : m ≤ k) (hr : r < m) (hc : c < k) :
    minorB G m r c = 0 := by
  simp only [minorB, hm, (show r < k by omega), hc, and_self, dite_true]
  refine Matrix.det_zero_of_row_eq (i := ⟨r, by omega⟩) (j := ⟨m, by omega⟩)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega) ?_
  ext b; simp [borderSub, hr]

/-- `minorB G m r c = 0` whenever `c < m` (duplicate column in `borderSub`). -/
theorem minorB_eq_zero_of_lt_right {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    {m r c : Nat} (hm : m ≤ k) (hr : r < k) (hc : c < m) :
    minorB G m r c = 0 := by
  simp only [minorB, hm, hr, (show c < k by omega), and_self, dite_true]
  refine Matrix.det_zero_of_column_eq (i := ⟨c, by omega⟩) (j := ⟨m, by omega⟩)
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega) ?_
  intro a; simp [borderSub, hc]

/-- Universal Hadamard/Cauchy-Schwarz bound on every bordered minor `minorB (gramMat B) m r c`. -/
theorem minorB_sq_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {m r c : Nat} (hm : m ≤ k) (hr : r < k) (hc : c < k) :
    (minorB (gramMat B) m r c : ℚ) ^ 2 ≤
      (bD (gramMat B) m : ℚ) ^ 2 * rowSqQ B r hr * rowSqQ B c hc := by
  by_cases hrm : r < m
  · rw [minorB_eq_zero_of_lt_left _ hm hrm hc]; simp
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (rowSqQ_nonneg B hr)) (rowSqQ_nonneg B hc)
  · by_cases hcm : c < m
    · rw [minorB_eq_zero_of_lt_right _ hm hr hcm]; simp
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (rowSqQ_nonneg B hr)) (rowSqQ_nonneg B hc)
    · have h1 := borderSub_det_gs B hdet hm hr hc (by omega) (by omega)
      rw [← bD_eq_prod_gsSqQ B hdet hm] at h1
      rw [h1, mul_pow]
      have hcs := gsDot_sq_le
        (fun t => (B ⟨r, hr⟩ t : ℚ) - ∑ l : Fin m, gsMuQ B r l.val hr (by omega) * bStar B l.val (by omega) t)
        (fun t => (B ⟨c, hc⟩ t : ℚ) - ∑ l : Fin m, gsMuQ B c l.val hc (by omega) * bStar B l.val (by omega) t)
      have hpr := gsDot_proj_le B hdet hm hr
      have hpc := gsDot_proj_le B hdet hm hc
      have hdp := mul_le_mul hpr hpc (gsDot_self_nonneg _) (rowSqQ_nonneg B hr)
      have hle := hcs.trans hdp
      calc (bD (gramMat B) m : ℚ) ^ 2 * _ ^ 2
          ≤ (bD (gramMat B) m : ℚ) ^ 2 * (rowSqQ B r hr * rowSqQ B c hc) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = (bD (gramMat B) m : ℚ) ^ 2 * rowSqQ B r hr * rowSqQ B c hc := by ring

/-- Upper bound `bD (gramMat B) m ≤ M0 ^ m` whenever every `gsSqQ B l ≤ M0`. -/
theorem bD_le_pow {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {M0 : ℚ} (hM0 : 0 ≤ M0) (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ M0)
    {m : Nat} (hm : m ≤ k) :
    (bD (gramMat B) m : ℚ) ≤ M0 ^ m := by
  rw [bD_eq_prod_gsSqQ B hdet hm]
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Fin.prod_univ_castSucc, pow_succ]
    have hnn : 0 ≤ ∏ l : Fin m', gsSqQ B l.val (by omega) :=
      Finset.prod_nonneg fun l _ => (bStar_props B hdet l.val (by omega)).2.1.le
    exact mul_le_mul (ih (by omega)) (hgs m' (by omega))
      (bStar_props B hdet m' (by omega)).2.1.le (pow_nonneg hM0 m')

/-- Size-reduced row norm bound: if `|mu_{i,l}| ≤ 1/2` for all `l < i` and `gsSqQ ≤ M0`,
then `||B[i]||^2 ≤ (1 + i/4) * M0`. -/
theorem rowSqQ_le_of_size_red {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {M0 : ℚ} (hM0 : 0 ≤ M0) (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ M0)
    {i : Nat} (hi : i < k)
    (hred : ∀ l, l < i → 2 * |minorB (gramMat B) l i l| ≤ bD (gramMat B) (l + 1)) :
    rowSqQ B i hi ≤ (1 + (i : ℚ) / 4) * M0 := by
  rw [rowSqQ_eq_bStar_sum B hdet hi]
  have hsum : ∑ l : Fin i, gsMuQ B i l.val hi (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin i, ((1 : ℚ) / 4) * M0 :=
    Finset.sum_le_sum fun l _ => by
      have hbd_pos : (0 : ℚ) < bD (gramMat B) (l.val + 1) := by
        exact_mod_cast bD_gram_pos B hdet (by omega)
      have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l.val < k) hi l.isLt.le
      have hredQ : (2 : ℚ) * |(minorB (gramMat B) l.val i l.val : ℚ)| ≤ (bD (gramMat B) (l.val + 1) : ℚ) := by
        exact_mod_cast hred l.val l.isLt
      have hsq : 4 * (minorB (gramMat B) l.val i l.val : ℚ) ^ 2 ≤ (bD (gramMat B) (l.val + 1) : ℚ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hredQ 2
        rw [mul_pow, sq_abs] at this; linarith
      rw [hm_eq, mul_pow] at hsq
      have hmu_sq : gsMuQ B i l.val hi (by omega) ^ 2 ≤ 1 / 4 := by
        have hp2 : 0 < (bD (gramMat B) (l.val + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
        nlinarith
      exact mul_le_mul hmu_sq (hgs l.val (by omega)) (bStar_props B hdet l.val (by omega)).2.1.le (by norm_num)
  have hconst : ∑ _l : Fin i, ((1 : ℚ) / 4) * M0 = ((i : ℚ) / 4) * M0 := by simp; ring
  rw [hconst] at hsum
  linarith [hgs i hi]

/-- Lower bound on `gsSqQ B j` from `lll_bstar_sq_lower`: `1 ≤ α^j * gsSqQ B j` for `99/100`-LLL prefix `0..j`. -/
theorem gsSqQ_lower_99 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {j : Nat} (hj : j < k)
    (hred : ∀ i, 1 ≤ i → i ≤ j → 2 * |minorB (gramMat B) (i - 1) i (i - 1)| ≤ bD (gramMat B) i)
    (hlov : ∀ i, 1 ≤ i → i ≤ j →
      (99 : Int) * bD (gramMat B) i ^ 2 - (100 : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1))) :
    (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj := by
  have h1 := lll_bstar_sq_lower B hdet (delta_num := 99) (delta_den := 100) hj
    (by decide) (by decide) (by decide) hred hlov
  have hα : ((4 * (100 : Nat) : ℚ) / ((4 * (99 : Nat) : ℚ) - (100 : Nat))) = (50 : ℚ) / 37 := by norm_num
  rw [hα] at h1
  by_contra hlt
  push Not at hlt
  have hnn : 0 ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j hj :=
    mul_nonneg (pow_nonneg (by norm_num) _) (bStar_props B hdet j hj).2.1.le
  have hpow : (((50 : ℚ) / 37) ^ j * gsSqQ B j hj) ^ (j + 1) < 1 ^ (j + 1) :=
    pow_lt_pow_left₀ hlt hnn (Nat.succ_ne_zero j)
  rw [one_pow] at hpow
  linarith

/-- One step of `lll_lovasz_step` on prefix `0..i-1` gives `gsSqQ B l ≤ (50/37)^(j-l) * gsSqQ B j` for `l ≤ j < i`. -/
theorem gsSqQ_ratio_99 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {l j : Nat} (hlj : l ≤ j) (hjk : j < k)
    (hred : ∀ a, 1 ≤ a → a ≤ j → 2 * |minorB (gramMat B) (a - 1) a (a - 1)| ≤ bD (gramMat B) a)
    (hlov : ∀ a, 1 ≤ a → a ≤ j →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1))) :
    gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j hjk := by
  have hwalk : ∀ (d : Nat) (hd : l + d ≤ j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ d * gsSqQ B (l + d) (by omega) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd'
      have h1 := ih (by omega)
      have h2 := lll_lovasz_step B hdet (i := l + d' + 1) (delta_num := 99) (delta_den := 100)
        (by omega) (by omega) (by decide) (by decide) (hred _ (by omega) (by omega)) (hlov _ (by omega) (by omega))
      have hα : ((4 * (100 : Nat) : ℚ) / ((4 * (99 : Nat) : ℚ) - (100 : Nat))) = (50 : ℚ) / 37 := by norm_num
      rw [hα] at h2
      have hidx : gsSqQ B (l + d' + 1 - 1) (by omega) = gsSqQ B (l + d') (by omega) := rfl
      rw [hidx] at h2
      rw [pow_succ]
      calc gsSqQ B l (by omega)
          ≤ ((50 : ℚ) / 37) ^ d' * gsSqQ B (l + d') (by omega) := h1
        _ ≤ ((50 : ℚ) / 37) ^ d' * (((50 : ℚ) / 37) * gsSqQ B (l + d' + 1) (by omega)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
        _ = ((50 : ℚ) / 37) ^ d' * ((50 : ℚ) / 37) * gsSqQ B (l + (d' + 1)) (by omega) := by ring_nf
  have hw := hwalk (j - l) (by omega)
  have heq : gsSqQ B (l + (j - l)) (by omega) = gsSqQ B j hjk := by congr 1; omega
  rwa [heq] at hw

/-- Exact `gsMuQ` transformation under `rowUpdate B i j q` (`j < i`):
- for `l > j`, unchanged;
- for `l = j`, `mu_{i,j} - q`;
- for `l < j`, `mu_{i,l} - q * mu_{j,l}`. -/
theorem gsMuQ_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j l : Nat} (hji : j < i) (hik : i < k) (hl : l < k) (q : Int) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    (∀ r (hr : r < i), ∀ r' : Fin k, bStar B' r (by omega) r' = bStar B r (by omega) r') ∧
    (l < j → gsMuQ B' i l hik hl = gsMuQ B i l hik hl - (q : ℚ) * gsMuQ B j l (by omega) hl) ∧
    (l = j → gsMuQ B' i l hik hl = gsMuQ B i l hik hl - (q : ℚ)) ∧
    (j < l → l < i → gsMuQ B' i l hik hl = gsMuQ B i l hik hl) := by
  intro B'
  have hb_eq : ∀ (r : Nat) (hr : r < i) (c : Fin k), B' ⟨r, by omega⟩ c = B ⟨r, by omega⟩ c := by
    intro r hr c
    have hne : (⟨r, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [B', rowUpdate, hne]
  have hbs : ∀ (r : Nat) (hr : r < i) (c : Fin k), bStar B' r (by omega) c = bStar B r (by omega) c := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr c
      have hmu_eq : ∀ (t : Nat) (ht : t < r),
          gsMuQ B' r t (by omega) (by omega) = gsMuQ B r t (by omega) (by omega) := by
        intro t ht
        simp only [gsMuQ, gsDot]
        have hd1 : ∑ x : Fin k, (B' ⟨r, by omega⟩ x : ℚ) * bStar B' t (by omega) x =
            ∑ x : Fin k, (B ⟨r, by omega⟩ x : ℚ) * bStar B t (by omega) x :=
          Finset.sum_congr rfl fun x _ => by rw [hb_eq r hr x, ih t ht (by omega) x]
        have hd2 : ∑ x : Fin k, bStar B' t (by omega) x * bStar B' t (by omega) x =
            ∑ x : Fin k, bStar B t (by omega) x * bStar B t (by omega) x :=
          Finset.sum_congr rfl fun x _ => by rw [ih t ht (by omega) x]
        rw [hd1, hd2]
      rw [bStar, bStar]
      change (B' ⟨r, by omega⟩ c : ℚ) - ∑ t : Fin r, (gsDot (fun x => (B' ⟨r, by omega⟩ x : ℚ)) (bStar B' t.val (by omega)) / gsDot (bStar B' t.val (by omega)) (bStar B' t.val (by omega))) * bStar B' t.val (by omega) c =
             (B ⟨r, by omega⟩ c : ℚ) - ∑ t : Fin r, (gsDot (fun x => (B ⟨r, by omega⟩ x : ℚ)) (bStar B t.val (by omega)) / gsDot (bStar B t.val (by omega)) (bStar B t.val (by omega))) * bStar B t.val (by omega) c
      rw [hb_eq r hr c]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by
        have hm := hmu_eq t.val t.isLt
        simp only [gsMuQ] at hm
        rw [hm, ih t.val t.isLt (by omega) c]
  have hdot_upd : ∀ (t : Nat) (ht : t < i),
      gsMuQ B' i t hik (by omega) = gsMuQ B i t hik (by omega) -
        (q : ℚ) * (gsDot (fun c => (B ⟨j, by omega⟩ c : ℚ)) (bStar B t (by omega)) / gsSqQ B t (by omega)) := by
    intro t ht
    simp only [gsMuQ, gsSqQ]
    have hbs_t : bStar B' t (by omega) = bStar B t (by omega) := funext fun c => hbs t ht c
    rw [hbs_t]
    have hbi : (fun c => (B' ⟨i, hik⟩ c : ℚ)) =
        fun c => (B ⟨i, hik⟩ c : ℚ) - (q : ℚ) * (B ⟨j, by omega⟩ c : ℚ) := by
      funext c; simp [B', rowUpdate]
    rw [hbi, gsDot_sub_left, gsDot_smul_left, sub_div, mul_div_assoc]
  refine ⟨fun r hr r' => hbs r hr r', ?_, ?_, ?_⟩
  · intro hlt
    rw [hdot_upd l (by omega)]; rfl
  · intro heq; subst heq
    rw [hdot_upd l hji]
    have hd : gsDot (fun c => (B ⟨l, hl⟩ c : ℚ)) (bStar B l hl) = gsSqQ B l hl := by
      have hrw := row_eq_bStar_sum B hl
      have : (fun c => (B ⟨l, hl⟩ c : ℚ)) = fun c => bStar B l hl c +
          ∑ t : Fin l, gsMuQ B l t.val hl (by omega) * bStar B t.val (by omega) c := funext hrw
      rw [this]
      have hg : ∀ a b c : Fin k → ℚ, gsDot (fun r => a r + b r) c = gsDot a c + gsDot b c := by
        intro a b c; simp only [gsDot, add_mul, Finset.sum_add_distrib]
      rw [hg, gsDot_sum_left]
      have hz : ∑ t : Fin l, gsDot (fun c => gsMuQ B l t.val hl (by omega) * bStar B t.val (by omega) c)
          (bStar B l hl) = 0 := Finset.sum_eq_zero fun t _ => by
        rw [gsDot_smul_left, gsDot_comm, (bStar_props B hdet l hl).1 t.val t.isLt, mul_zero]
      rw [hz, add_zero]; rfl
    rw [hd, div_self (bStar_props B hdet l hl).2.1.ne', mul_one]
  · intro hgt hlt
    rw [hdot_upd l hlt]
    have hrw := row_eq_bStar_sum B (by omega : j < k)
    have : (fun c => (B ⟨j, by omega⟩ c : ℚ)) = fun c => bStar B j (by omega) c +
        ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) c := funext hrw
    rw [this]
    have hg : ∀ a b c : Fin k → ℚ, gsDot (fun r => a r + b r) c = gsDot a c + gsDot b c := by
      intro a b c; simp only [gsDot, add_mul, Finset.sum_add_distrib]
    rw [hg, gsDot_comm (bStar B j (by omega)), (bStar_props B hdet l hl).1 j hgt, zero_add, gsDot_sum_left]
    have hz : ∑ t : Fin j, gsDot (fun c => gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) c)
        (bStar B l hl) = 0 := Finset.sum_eq_zero fun t _ => by
      rw [gsDot_smul_left, gsDot_comm, (bStar_props B hdet l hl).1 t.val (by omega), mul_zero]
    rw [hz, zero_div, mul_zero, sub_zero]

/-- Exact geometric `gsMuQ` growth bound for one `lll_sr` step (`j < i < k`, `k ≤ 28`):
maintains `mu_{i,l}^2 * gsSqQ B l ≤ D * (50/37)^(j - l) * M0` with `D' = (18 / 5) * D`
via weighted Cauchy-Schwarz `(a + b + c)^2 ≤ (19/12) * (a^2 + 2*b^2 + 12*c^2)`. -/
theorem lll_sr_mu_step {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (_hk28 : k ≤ 28) {i j : Nat} (hji : j < i) (hik : i < k)
    {M0 D : ℚ} (hM0 : 0 ≤ M0) (hD : 5 ≤ D)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M0)
    (hred_pref : ∀ a b, 1 ≤ a → a < i → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1))
    (hlov_pref : ∀ a, 1 ≤ a → a < i →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1)))
    (hbound_cur : ∀ l (hl : l ≤ j),
      gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) ≤ D * ((50 : ℚ) / 37) ^ (j - l) * M0)
    (q : Int)
    (hq : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1)) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    (q : ℚ) ^ 2 ≤ 2 * (((50 : ℚ) / 37) ^ j * D * M0 + 1 / 4) ∧
    (∀ l (hl : l < j),
      gsMuQ B' i l hik (by omega) ^ 2 * gsSqQ B' l (by omega) ≤
        ((18 : ℚ) / 5 * D) * ((50 : ℚ) / 37) ^ (j - 1 - l) * M0) ∧
    (2 * |minorB (gramMat B') j i j| ≤ bD (gramMat B') (j + 1)) := by
  intro B'
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowUpdate B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q]; exact hdet
  have hα_ge1 : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  have hred_j : ∀ a, 1 ≤ a → a ≤ j → 2 * |minorB (gramMat B) (a - 1) a (a - 1)| ≤ bD (gramMat B) a :=
    fun a ha haj => by
      have := hred_pref a (a - 1) ha (by omega) (by omega)
      rwa [show a - 1 + 1 = a by omega] at this
  have hlov_j : ∀ a, 1 ≤ a → a ≤ j →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1)) :=
    fun a ha haj => hlov_pref a ha (by omega)
  have hlow_j := gsSqQ_lower_99 B hdet (by omega : j < k) hred_j hlov_j
  have hsj_pos := (bStar_props B hdet j (by omega)).2.1
  have hq_err : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 ≤ 1 / 4 := by
    have hbd_pos : (0 : ℚ) < bD (gramMat B) (j + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hqQ : (2 : ℚ) * |(minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ)| ≤
        (bD (gramMat B) (j + 1) : ℚ) := by exact_mod_cast hq
    have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : j < k) hik hji.le
    rw [hm_eq] at hqQ
    have hsq := pow_le_pow_left₀ (by positivity) hqQ 2
    rw [mul_pow, sq_abs] at hsq
    have : (bD (gramMat B) (j + 1) : ℚ) ^ 2 * (4 * (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2) ≤
        (bD (gramMat B) (j + 1) : ℚ) ^ 2 * 1 := by linarith
    have hbd_p2 : 0 < (bD (gramMat B) (j + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
    nlinarith
  have hbj : gsMuQ B i j hik (by omega) ^ 2 * gsSqQ B j (by omega) ≤ D * M0 := by
    have hb := hbound_cur j le_rfl
    simpa [Nat.sub_self] using hb
  have hmuij_sq : gsMuQ B i j hik (by omega) ^ 2 ≤ ((50 : ℚ) / 37) ^ j * D * M0 := by
    have h1 : gsMuQ B i j hik (by omega) ^ 2 * 1 ≤
        gsMuQ B i j hik (by omega) ^ 2 * (((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega)) :=
      mul_le_mul_of_nonneg_left hlow_j (sq_nonneg _)
    calc gsMuQ B i j hik (by omega) ^ 2
        ≤ ((50 : ℚ) / 37) ^ j * (gsMuQ B i j hik (by omega) ^ 2 * gsSqQ B j (by omega)) := by linarith
      _ ≤ ((50 : ℚ) / 37) ^ j * (D * M0) :=
          mul_le_mul_of_nonneg_left hbj (by positivity)
      _ = ((50 : ℚ) / 37) ^ j * D * M0 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hq_decomp : (q : ℚ) = gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ)) := by ring
    rw [hq_decomp]
    have h2sq : (gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ))) ^ 2 ≤
        2 * (gsMuQ B i j hik (by omega) ^ 2 + (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2) := by
      have := sq_nonneg (gsMuQ B i j hik (by omega) + (gsMuQ B i j hik (by omega) - (q : ℚ)))
      linarith
    linarith
  · intro l hl
    have hgs_eq : gsSqQ B' l (by omega) = gsSqQ B l (by omega) :=
      gsSqQ_rowUpdate_eq B hdet hji hik (by omega) q
    rw [hgs_eq, (gsMuQ_rowUpdate B hdet hji hik (by omega) q).2.1 hl]
    have hmu_jl_sq : gsMuQ B j l (by omega) (by omega) ^ 2 ≤ 1 / 4 := by
      have hbd_pos : (0 : ℚ) < bD (gramMat B) (l + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hbd_p2 : 0 < (bD (gramMat B) (l + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
      have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l < k) (by omega : j < k) hl.le
      have hred_jl : (2 : ℚ) * |(minorB (gramMat B) l j l : ℚ)| ≤ (bD (gramMat B) (l + 1) : ℚ) := by
        exact_mod_cast hred_pref j l (by omega) (by omega) hl
      have hsq := pow_le_pow_left₀ (by positivity) hred_jl 2
      rw [mul_pow, sq_abs, hm_eq, mul_pow] at hsq
      nlinarith
    have hratio : gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) :=
      gsSqQ_ratio_99 B hdet hl.le (by omega : j < k) hred_j hlov_j
    have hpow_ge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (j - l) := one_le_pow₀ hα_ge1
    have hpow_nn : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ (j - l) := by positivity
    have hsl_pos := (bStar_props B hdet l (by omega)).2.1
    have hterm1 := hbound_cur l hl.le
    have hterm2 : gsMuQ B i j hik (by omega) ^ 2 * (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)) ≤
        (1 / 4) * D * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
      have hA : gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega) ≤
          (1 / 4) * (((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :=
        mul_le_mul hmu_jl_sq hratio hsl_pos.le (by norm_num)
      calc _ ≤ gsMuQ B i j hik (by omega) ^ 2 * ((1 / 4) * (((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))) :=
            mul_le_mul_of_nonneg_left hA (sq_nonneg _)
        _ = (1 / 4) * ((50 : ℚ) / 37) ^ (j - l) * (gsMuQ B i j hik (by omega) ^ 2 * gsSqQ B j (by omega)) := by ring
        _ ≤ (1 / 4) * ((50 : ℚ) / 37) ^ (j - l) * (D * M0) :=
            mul_le_mul_of_nonneg_left hbj (by positivity)
        _ = (1 / 4) * D * ((50 : ℚ) / 37) ^ (j - l) * M0 := by ring
    have hterm3 : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 *
        (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)) ≤
        (1 / 16) * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
      have h16 : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 *
          (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)) ≤ (1 / 16) * M0 := by
        calc _ ≤ (1 / 4) * ((1 / 4) * M0) :=
              mul_le_mul hq_err (mul_le_mul hmu_jl_sq (hgs l (by omega)) hsl_pos.le (by norm_num))
                (mul_nonneg (sq_nonneg _) hsl_pos.le) (by norm_num)
          _ = (1 / 16) * M0 := by ring
      have hscale : (1 / 16 : ℚ) * M0 ≤ (1 / 16) * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
        have := mul_le_mul_of_nonneg_right hpow_ge1 hM0
        linarith
      exact h16.trans hscale
    -- Weighted Cauchy-Schwarz: (A + B + C)^2 ≤ (19/12) * (A^2 + 2*B^2 + 12*C^2)
    have h3sq : (gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)) ^ 2 ≤
        (19 / 12 : ℚ) * (gsMuQ B i l hik (by omega) ^ 2 +
          2 * (gsMuQ B i j hik (by omega) ^ 2 * gsMuQ B j l (by omega) (by omega) ^ 2) +
          12 * ((gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 * gsMuQ B j l (by omega) (by omega) ^ 2)) := by
      have hrewrite : gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega) =
          gsMuQ B i l hik (by omega) - gsMuQ B i j hik (by omega) * gsMuQ B j l (by omega) (by omega) +
          (gsMuQ B i j hik (by omega) - (q : ℚ)) * gsMuQ B j l (by omega) (by omega) := by ring
      rw [hrewrite]
      set A := gsMuQ B i l hik (by omega)
      set Bv := -(gsMuQ B i j hik (by omega) * gsMuQ B j l (by omega) (by omega))
      set C := (gsMuQ B i j hik (by omega) - (q : ℚ)) * gsMuQ B j l (by omega) (by omega)
      have hcs : (A + Bv + C) ^ 2 ≤ (19 / 12 : ℚ) * (A ^ 2 + 2 * Bv ^ 2 + 12 * C ^ 2) := by
        nlinarith [sq_nonneg (A - 2 * Bv), sq_nonneg (A - 12 * C), sq_nonneg (2 * Bv - 12 * C)]
      have hBv : Bv ^ 2 = gsMuQ B i j hik (by omega) ^ 2 * gsMuQ B j l (by omega) (by omega) ^ 2 := by
        dsimp only [Bv]; ring
      have hC : C ^ 2 = (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 * gsMuQ B j l (by omega) (by omega) ^ 2 := by
        dsimp only [C]; ring
      have hABC : A + Bv + C = gsMuQ B i l hik (by omega) - gsMuQ B i j hik (by omega) * gsMuQ B j l (by omega) (by omega) +
          (gsMuQ B i j hik (by omega) - (q : ℚ)) * gsMuQ B j l (by omega) (by omega) := by dsimp only [A, Bv, C]; ring
      rw [← hABC, ← hBv, ← hC]; exact hcs
    have hmul_s := mul_le_mul_of_nonneg_right h3sq hsl_pos.le
    have hpow_step : ((50 : ℚ) / 37) ^ (j - l) = ((50 : ℚ) / 37) * ((50 : ℚ) / 37) ^ (j - 1 - l) := by
      have : j - l = (j - 1 - l) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hsum_le : (gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)) ^ 2 *
        gsSqQ B l (by omega) ≤ (209 / 80 : ℚ) * D * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
      have hpm : 0 ≤ ((50 : ℚ) / 37) ^ (j - l) * M0 := mul_nonneg hpow_nn hM0
      have hD5 : (12 / 16 : ℚ) * (((50 : ℚ) / 37) ^ (j - l) * M0) ≤
          (3 / 20 : ℚ) * D * (((50 : ℚ) / 37) ^ (j - l) * M0) := by nlinarith
      linarith
    have h4a : ((209 / 80 : ℚ) * D * ((50 : ℚ) / 37) ^ (j - l) * M0 : ℚ) ≤
        ((18 : ℚ) / 5 * D) * ((50 : ℚ) / 37) ^ (j - 1 - l) * M0 := by
      rw [hpow_step]
      have hpm : 0 ≤ D * ((50 : ℚ) / 37) ^ (j - 1 - l) * M0 := by positivity
      have : (209 / 80 : ℚ) * (50 / 37) ≤ 18 / 5 := by norm_num
      nlinarith
    exact hsum_le.trans h4a
  · rw [minorB_rowUpdate_eq B hji hik q, bD_rowUpdate_eq B hji hik q (by omega)]
    exact hq

/-- Tight weighted Cauchy-Schwarz: `(a + b + c)^2 ≤ (49/32) * (a^2 + 2*b^2 + 32*c^2)`
(weights `1, 1/2, 1/32`). -/
theorem weighted_cs3 (a b c : ℚ) :
    (a + b + c) ^ 2 ≤ (49 / 32 : ℚ) * (a ^ 2 + 2 * b ^ 2 + 32 * c ^ 2) := by
  have h1 := sq_nonneg (a - 2 * b)
  have h2 := sq_nonneg (a - 32 * c)
  have h3 := sq_nonneg (2 * b - 32 * c)
  linarith

/-- Tighter size-reduction step for `dim-33` using `weighted_cs3` (`(1 + 1/2 + 1/32) = 49/32`).
Given `μ_{i,l}^2 * gsSqQ B l ≤ D * (50/37)^(j - l) * M0` for all `l ≤ j`, reducing row `i`
against row `j` yields:
1. `q^2 ≤ 2 * ((50/37)^j * D * M0 + 1/4)`,
2. `μ'_{i,l}^2 * gsSqQ B' l ≤ ((49/32) * (50/37) * ((3/2) * D + 2)) * (50/37)^(j - 1 - l) * M0`
   for all `l < j`,
3. `2 * |minorB G' j i j| ≤ bD G' (j + 1)`. -/
theorem lll_sr_mu_step_tight {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hji : j < i) (hik : i < k)
    {M0 D : ℚ} (hM0 : 0 ≤ M0) (_hD : 0 ≤ D)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M0)
    (hred_pref : ∀ a b, 1 ≤ a → a < i → b < a →
      2 * |minorB (gramMat B) b a b| ≤ bD (gramMat B) (b + 1))
    (hlov_pref : ∀ a, 1 ≤ a → a < i →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1)))
    (hbound_cur : ∀ l (hl : l ≤ j),
      gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) ≤ D * ((50 : ℚ) / 37) ^ (j - l) * M0)
    (q : Int)
    (hq : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1)) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    (q : ℚ) ^ 2 ≤ 2 * (((50 : ℚ) / 37) ^ j * D * M0 + 1 / 4) ∧
    (∀ l (hl : l < j),
      gsMuQ B' i l hik (by omega) ^ 2 * gsSqQ B' l (by omega) ≤
        ((49 : ℚ) / 32 * ((50 : ℚ) / 37) * ((3 : ℚ) / 2 * D + 2)) *
          ((50 : ℚ) / 37) ^ (j - 1 - l) * M0) ∧
    (2 * |minorB (gramMat B') j i j| ≤ bD (gramMat B') (j + 1)) := by
  intro B'
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowUpdate B (fun h => by have := congrArg Fin.val h; dsimp at this; omega) q]; exact hdet
  have hα_ge1 : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  have hred_j : ∀ a, 1 ≤ a → a ≤ j → 2 * |minorB (gramMat B) (a - 1) a (a - 1)| ≤ bD (gramMat B) a :=
    fun a ha haj => by
      have := hred_pref a (a - 1) ha (by omega) (by omega)
      rwa [show a - 1 + 1 = a by omega] at this
  have hlov_j : ∀ a, 1 ≤ a → a ≤ j →
      (99 : Int) * bD (gramMat B) a ^ 2 - (100 : Int) * minorB (gramMat B) (a - 1) a (a - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (a + 1) * bD (gramMat B) (a - 1)) :=
    fun a ha haj => hlov_pref a ha (by omega)
  have hlow_j := gsSqQ_lower_99 B hdet (by omega : j < k) hred_j hlov_j
  have hq_err : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 ≤ 1 / 4 := by
    have hbd_pos : (0 : ℚ) < bD (gramMat B) (j + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hqQ : (2 : ℚ) * |(minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ)| ≤
        (bD (gramMat B) (j + 1) : ℚ) := by exact_mod_cast hq
    have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : j < k) hik hji.le
    rw [hm_eq] at hqQ
    have hsq := pow_le_pow_left₀ (by positivity) hqQ 2
    rw [mul_pow, sq_abs] at hsq
    have hbd_p2 : 0 < (bD (gramMat B) (j + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
    nlinarith
  have hbj : gsMuQ B i j hik (by omega) ^ 2 * gsSqQ B j (by omega) ≤ D * M0 := by
    have hb := hbound_cur j le_rfl
    simpa [Nat.sub_self] using hb
  have hmuij_sq : gsMuQ B i j hik (by omega) ^ 2 ≤ ((50 : ℚ) / 37) ^ j * D * M0 := by
    have h1 : gsMuQ B i j hik (by omega) ^ 2 * 1 ≤
        gsMuQ B i j hik (by omega) ^ 2 * (((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega)) :=
      mul_le_mul_of_nonneg_left hlow_j (sq_nonneg _)
    calc gsMuQ B i j hik (by omega) ^ 2
        ≤ ((50 : ℚ) / 37) ^ j * (gsMuQ B i j hik (by omega) ^ 2 * gsSqQ B j (by omega)) := by linarith
      _ ≤ ((50 : ℚ) / 37) ^ j * (D * M0) :=
          mul_le_mul_of_nonneg_left hbj (by positivity)
      _ = ((50 : ℚ) / 37) ^ j * D * M0 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hq_decomp : (q : ℚ) = gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ)) := by ring
    rw [hq_decomp]
    have h2sq : (gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ))) ^ 2 ≤
        2 * (gsMuQ B i j hik (by omega) ^ 2 + (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2) := by
      have := sq_nonneg (gsMuQ B i j hik (by omega) + (gsMuQ B i j hik (by omega) - (q : ℚ)))
      linarith
    linarith
  · intro l hl
    have hgs_eq : gsSqQ B' l (by omega) = gsSqQ B l (by omega) :=
      gsSqQ_rowUpdate_eq B hdet hji hik (by omega) q
    rw [hgs_eq, (gsMuQ_rowUpdate B hdet hji hik (by omega) q).2.1 hl]
    have hmu_jl_sq : gsMuQ B j l (by omega) (by omega) ^ 2 ≤ 1 / 4 := by
      have hbd_pos : (0 : ℚ) < bD (gramMat B) (l + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hbd_p2 : 0 < (bD (gramMat B) (l + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
      have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l < k) (by omega : j < k) hl.le
      have hred_jl : (2 : ℚ) * |(minorB (gramMat B) l j l : ℚ)| ≤ (bD (gramMat B) (l + 1) : ℚ) := by
        exact_mod_cast hred_pref j l (by omega) (by omega) hl
      have hsq := pow_le_pow_left₀ (by positivity) hred_jl 2
      rw [mul_pow, sq_abs, hm_eq, mul_pow] at hsq
      nlinarith
    have hratio : gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) :=
      gsSqQ_ratio_99 B hdet hl.le (by omega : j < k) hred_j hlov_j
    have hpow_ge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (j - l) := one_le_pow₀ hα_ge1
    have hsl_pos := (bStar_props B hdet l (by omega)).2.1
    have hterm1 := hbound_cur l hl.le
    have hterm2 : gsMuQ B i j hik (by omega) ^ 2 *
        (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)) ≤
        (1 / 4) * D * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
      have hA : gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega) ≤
          (1 / 4) * (((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :=
        mul_le_mul hmu_jl_sq hratio hsl_pos.le (by norm_num)
      calc _ ≤ gsMuQ B i j hik (by omega) ^ 2 *
              ((1 / 4) * (((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))) :=
            mul_le_mul_of_nonneg_left hA (sq_nonneg _)
        _ = (1 / 4) * ((50 : ℚ) / 37) ^ (j - l) *
              (gsMuQ B i j hik (by omega) ^ 2 * gsSqQ B j (by omega)) := by ring
        _ ≤ (1 / 4) * ((50 : ℚ) / 37) ^ (j - l) * (D * M0) :=
            mul_le_mul_of_nonneg_left hbj (by positivity)
        _ = (1 / 4) * D * ((50 : ℚ) / 37) ^ (j - l) * M0 := by ring
    have hterm3 : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 *
        (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)) ≤
        (1 / 16) * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
      have h16 : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 *
          (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)) ≤ (1 / 16) * M0 := by
        calc _ ≤ (1 / 4) * ((1 / 4) * M0) :=
              mul_le_mul hq_err (mul_le_mul hmu_jl_sq (hgs l (by omega)) hsl_pos.le (by norm_num))
                (mul_nonneg (sq_nonneg _) hsl_pos.le) (by norm_num)
          _ = (1 / 16) * M0 := by ring
      have hscale : (1 / 16 : ℚ) * M0 ≤ (1 / 16) * ((50 : ℚ) / 37) ^ (j - l) * M0 := by
        have := mul_le_mul_of_nonneg_right hpow_ge1 hM0
        linarith
      exact h16.trans hscale
    have h3sq' := weighted_cs3
      (gsMuQ B i l hik (by omega))
      (-(gsMuQ B i j hik (by omega) * gsMuQ B j l (by omega) (by omega)))
      ((gsMuQ B i j hik (by omega) - (q : ℚ)) * gsMuQ B j l (by omega) (by omega))
    have hrew' : gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega) =
        gsMuQ B i l hik (by omega) +
        (-(gsMuQ B i j hik (by omega) * gsMuQ B j l (by omega) (by omega))) +
        ((gsMuQ B i j hik (by omega) - (q : ℚ)) * gsMuQ B j l (by omega) (by omega)) := by ring
    rw [← hrew'] at h3sq'
    have hsum_le :
        (gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)) ^ 2 *
          gsSqQ B l (by omega) ≤
        (49 / 32 : ℚ) * ((3 / 2 * D + 2) * ((50 : ℚ) / 37) ^ (j - l) * M0) := by
      have hm := mul_le_mul_of_nonneg_right h3sq' hsl_pos.le
      calc _ ≤ (49 / 32 : ℚ) *
              (gsMuQ B i l hik (by omega) ^ 2 * gsSqQ B l (by omega) +
               2 * (gsMuQ B i j hik (by omega) ^ 2 *
                      (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega))) +
               32 * ((gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 *
                      (gsMuQ B j l (by omega) (by omega) ^ 2 * gsSqQ B l (by omega)))) := by
            linarith
        _ ≤ (49 / 32 : ℚ) *
              (D * ((50 : ℚ) / 37) ^ (j - l) * M0 +
               2 * ((1 / 4) * D * ((50 : ℚ) / 37) ^ (j - l) * M0) +
               32 * ((1 / 16) * ((50 : ℚ) / 37) ^ (j - l) * M0)) := by
            nlinarith
        _ = (49 / 32 : ℚ) * ((3 / 2 * D + 2) * ((50 : ℚ) / 37) ^ (j - l) * M0) := by ring
    have hpow_step : ((50 : ℚ) / 37) ^ (j - l) =
        ((50 : ℚ) / 37) * ((50 : ℚ) / 37) ^ (j - 1 - l) := by
      rw [show j - l = (j - 1 - l) + 1 by omega, pow_succ, mul_comm]
    rw [hpow_step] at hsum_le
    calc _ ≤ (49 / 32 : ℚ) * ((3 / 2 * D + 2) *
              (((50 : ℚ) / 37) * ((50 : ℚ) / 37) ^ (j - 1 - l)) * M0) := hsum_le
      _ = ((49 : ℚ) / 32 * ((50 : ℚ) / 37) * ((3 : ℚ) / 2 * D + 2)) *
            ((50 : ℚ) / 37) ^ (j - 1 - l) * M0 := by ring
  · rw [minorB_rowUpdate_eq B hji hik q, bD_rowUpdate_eq B hji hik q (by omega)]
    exact hq

/-- Unweighted size-reduction step for `|gsMuQ| + 1/2` (no Lovász condition required):
If rows `0..i-1` are size-reduced (`|μ_{r,l}| ≤ 1/2` for `l < r < i`),
`∀ l ≤ j, |μ_{i,l}| + 1/2 ≤ D`, and `2 * |minorB G j i j - q * bD G (j+1)| ≤ bD G (j+1)`:
1. `|(q : ℚ)| ≤ D`,
2. `∀ l < j, |μ'_{i,l}| + 1/2 ≤ (3/2) * D`,
3. `2 * |minorB G' j i j| ≤ bD G' (j + 1)`. -/
theorem lll_sr_mu_step_unweighted {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hji : j < i) (hik : i < k)
    {D : ℚ} (_hD : 1 / 2 ≤ D)
    (hred_pref : ∀ r (hr : r < i), ∀ l, l < r →
      2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1))
    (hbound_cur : ∀ l (hl : l ≤ j),
      |gsMuQ B i l hik (by omega)| + 1 / 2 ≤ D)
    (q : Int)
    (hq : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1)) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    |(q : ℚ)| ≤ D ∧
    (∀ l (hl : l < j), |gsMuQ B' i l hik (by omega)| + 1 / 2 ≤ ((3 : ℚ) / 2) * D) ∧
    (2 * |minorB (gramMat B') j i j| ≤ bD (gramMat B') (j + 1)) := by
  intro B'
  have hq_err : |gsMuQ B i j hik (by omega) - (q : ℚ)| ≤ 1 / 2 := by
    have hbd_pos : (0 : ℚ) < bD (gramMat B) (j + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hqQ : (2 : ℚ) * |(minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ)| ≤
        (bD (gramMat B) (j + 1) : ℚ) := by exact_mod_cast hq
    have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : j < k) hik hji.le
    have hfac : (minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ) =
        (bD (gramMat B) (j + 1) : ℚ) * (gsMuQ B i j hik (by omega) - (q : ℚ)) := by
      rw [hm_eq]; ring
    rw [hfac, abs_mul, abs_of_pos hbd_pos] at hqQ
    nlinarith
  have hq_le_D : |(q : ℚ)| ≤ D := by
    have htri : |(q : ℚ)| ≤ |gsMuQ B i j hik (by omega)| + |gsMuQ B i j hik (by omega) - (q : ℚ)| := by
      calc |(q : ℚ)| = |gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hcur := hbound_cur j le_rfl
    linarith
  refine ⟨hq_le_D, ?_, ?_⟩
  · intro l hl
    rw [(gsMuQ_rowUpdate B hdet hji hik (by omega) q).2.1 hl]
    have hmu_jl : |gsMuQ B j l (by omega) (by omega)| ≤ 1 / 2 := by
      have hbd_pos : (0 : ℚ) < bD (gramMat B) (l + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l < k) (by omega : j < k) hl.le
      have hred_jl : (2 : ℚ) * |(minorB (gramMat B) l j l : ℚ)| ≤ (bD (gramMat B) (l + 1) : ℚ) := by
        exact_mod_cast hred_pref j hji l hl
      rw [hm_eq, abs_mul, abs_of_pos hbd_pos] at hred_jl
      nlinarith
    have htri : |gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)| ≤
        |gsMuQ B i l hik (by omega)| + |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| := by
      calc |gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)|
          ≤ |gsMuQ B i l hik (by omega)| + |(q : ℚ) * gsMuQ B j l (by omega) (by omega)| := abs_sub _ _
        _ = |gsMuQ B i l hik (by omega)| + |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| := by rw [abs_mul]
    have hmul : |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| ≤ D * (1 / 2) :=
      mul_le_mul hq_le_D hmu_jl (abs_nonneg _) (by linarith)
    have hcur := hbound_cur l hl.le
    linarith
  · rw [minorB_rowUpdate_eq B hji hik q, bD_rowUpdate_eq B hji hik q (by omega)]
    exact hq

/-- Tight weighted window size-reduction step for `gsMuQ^2 * (gsSqQ * W)` using
Young's inequality `(a + b)^2 ≤ (3/2) a^2 + 3 b^2` and `q^2 ≤ (33/32) μ_{i,j}^2 + 33/4`.
With weight `W` (`W l = 1` for `l ≥ a`, `W l = 1 / C_gap` for `l < a`), the ratio condition
holds with `C_rat = 1` across the window boundary `t = a`, giving per-step growth factor
`3/2 + 99/128 = 291/128 = 2.2734375` at every single step `j = i-1..0` and paying `C_gap`
linearly **once** in `rowSqQ`. -/
theorem lll_sr_mu_step_window {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hji : j < i) (hik : i < k)
    {C_lo M0 D : ℚ} {W : Nat → ℚ}
    (hC_lo : 0 ≤ C_lo) (hM0 : 0 ≤ M0) (_hD : 0 ≤ D)
    (hW_pos : ∀ l, l < i → 0 < W l) (hW_le1 : ∀ l, l < i → W l ≤ 1)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M0)
    (hred_pref : ∀ r (hr : r < i), ∀ l, l < r →
      2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1))
    (hlow_j : (1 : ℚ) ≤ C_lo * (gsSqQ B j (by omega) * W j))
    (hratio : ∀ l (hl : l < j),
      gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j))
    (hbound_cur : ∀ l (hl : l ≤ j),
      gsMuQ B i l hik (by omega) ^ 2 * (gsSqQ B l (by omega) * W l) ≤
        ((50 : ℚ) / 37) ^ (i - 1 - l) * D)
    (q : Int)
    (hq : 2 * |minorB (gramMat B) j i j - q * bD (gramMat B) (j + 1)| ≤ bD (gramMat B) (j + 1)) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    (q : ℚ) ^ 2 ≤ (33 : ℚ) / 32 * (C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D) + 33 / 4 ∧
    (∀ l (hl : l < j),
      gsMuQ B' i l hik (by omega) ^ 2 * (gsSqQ B' l (by omega) * W l) ≤
        ((50 : ℚ) / 37) ^ (i - 1 - l) * ((291 : ℚ) / 128 * D + (99 : ℚ) / 16 * M0)) ∧
    (2 * |minorB (gramMat B') j i j| ≤ bD (gramMat B') (j + 1)) := by
  intro B'
  have hα_ge1 : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  have hq_err : (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 ≤ 1 / 4 := by
    have hbd_pos : (0 : ℚ) < bD (gramMat B) (j + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
    have hqQ : (2 : ℚ) * |(minorB (gramMat B) j i j : ℚ) - (q : ℚ) * (bD (gramMat B) (j + 1) : ℚ)| ≤
        (bD (gramMat B) (j + 1) : ℚ) := by exact_mod_cast hq
    have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : j < k) hik hji.le
    rw [hm_eq] at hqQ
    have hsq := pow_le_pow_left₀ (by positivity) hqQ 2
    rw [mul_pow, sq_abs] at hsq
    have hbd_p2 : 0 < (bD (gramMat B) (j + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
    nlinarith
  have hq_sq : (q : ℚ) ^ 2 ≤ (33 : ℚ) / 32 * gsMuQ B i j hik (by omega) ^ 2 + 33 / 4 := by
    have hyoung : (gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ))) ^ 2 ≤
        (33 : ℚ) / 32 * gsMuQ B i j hik (by omega) ^ 2 + 33 * (gsMuQ B i j hik (by omega) - (q : ℚ)) ^ 2 := by
      have := sq_nonneg (gsMuQ B i j hik (by omega) + 32 * (gsMuQ B i j hik (by omega) - (q : ℚ)))
      linarith
    have hq_eq : (q : ℚ) ^ 2 = (gsMuQ B i j hik (by omega) - (gsMuQ B i j hik (by omega) - (q : ℚ))) ^ 2 := by ring
    rw [hq_eq]; linarith
  have hbj : gsMuQ B i j hik (by omega) ^ 2 * (gsSqQ B j (by omega) * W j) ≤
      ((50 : ℚ) / 37) ^ (i - 1 - j) * D := hbound_cur j le_rfl
  have hmuij_sq : gsMuQ B i j hik (by omega) ^ 2 ≤
      C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D := by
    have h1 : gsMuQ B i j hik (by omega) ^ 2 * 1 ≤
        gsMuQ B i j hik (by omega) ^ 2 * (C_lo * (gsSqQ B j (by omega) * W j)) :=
      mul_le_mul_of_nonneg_left hlow_j (sq_nonneg _)
    calc gsMuQ B i j hik (by omega) ^ 2
        ≤ C_lo * (gsMuQ B i j hik (by omega) ^ 2 * (gsSqQ B j (by omega) * W j)) := by linarith
      _ ≤ C_lo * (((50 : ℚ) / 37) ^ (i - 1 - j) * D) :=
          mul_le_mul_of_nonneg_left hbj hC_lo
      _ = C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D := by ring
  refine ⟨by linarith, ?_, ?_⟩
  · intro l hl
    have hgs_eq : gsSqQ B' l (by omega) = gsSqQ B l (by omega) :=
      gsSqQ_rowUpdate_eq B hdet hji hik (by omega) q
    rw [hgs_eq, (gsMuQ_rowUpdate B hdet hji hik (by omega) q).2.1 hl]
    have hmu_jl_sq : gsMuQ B j l (by omega) (by omega) ^ 2 ≤ 1 / 4 := by
      have hbd_pos : (0 : ℚ) < bD (gramMat B) (l + 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
      have hbd_p2 : 0 < (bD (gramMat B) (l + 1) : ℚ) ^ 2 := sq_pos_of_pos hbd_pos
      have hm_eq := minorB_eq_bD_mul_gsMuQ B hdet (by omega : l < k) (by omega : j < k) hl.le
      have hred_jl : (2 : ℚ) * |(minorB (gramMat B) l j l : ℚ)| ≤ (bD (gramMat B) (l + 1) : ℚ) := by
        exact_mod_cast hred_pref j hji l hl
      have hsq := pow_le_pow_left₀ (by positivity) hred_jl 2
      rw [mul_pow, sq_abs, hm_eq, mul_pow] at hsq
      nlinarith
    have hsl_pos := (bStar_props B hdet l (by omega)).2.1
    have hWl_pos := hW_pos l (by omega)
    have hWl_le1 := hW_le1 l (by omega)
    have hsw_pos : 0 < gsSqQ B l (by omega) * W l := mul_pos hsl_pos hWl_pos
    have hyoung : (gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)) ^ 2 ≤
        (3 : ℚ) / 2 * gsMuQ B i l hik (by omega) ^ 2 + 3 * ((q : ℚ) * gsMuQ B j l (by omega) (by omega)) ^ 2 := by
      have := sq_nonneg (gsMuQ B i l hik (by omega) + 2 * ((q : ℚ) * gsMuQ B j l (by omega) (by omega)))
      linarith
    have h1 := hbound_cur l hl.le
    have hpow_split : ((50 : ℚ) / 37) ^ (j - l) * ((50 : ℚ) / 37) ^ (i - 1 - j) =
        ((50 : ℚ) / 37) ^ (i - 1 - l) := by
      rw [← pow_add, show j - l + (i - 1 - j) = i - 1 - l by omega]
    have hpow_ge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) := one_le_pow₀ hα_ge1
    have hterm_mu : gsMuQ B i j hik (by omega) ^ 2 * (gsSqQ B l (by omega) * W l) ≤
        ((50 : ℚ) / 37) ^ (i - 1 - l) * D := by
      calc gsMuQ B i j hik (by omega) ^ 2 * (gsSqQ B l (by omega) * W l)
          ≤ gsMuQ B i j hik (by omega) ^ 2 * (((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) :=
            mul_le_mul_of_nonneg_left (hratio l hl) (sq_nonneg _)
        _ = ((50 : ℚ) / 37) ^ (j - l) * (gsMuQ B i j hik (by omega) ^ 2 * (gsSqQ B j (by omega) * W j)) := by ring
        _ ≤ ((50 : ℚ) / 37) ^ (j - l) * (((50 : ℚ) / 37) ^ (i - 1 - j) * D) :=
            mul_le_mul_of_nonneg_left hbj (by positivity)
        _ = (((50 : ℚ) / 37) ^ (j - l) * ((50 : ℚ) / 37) ^ (i - 1 - j)) * D := by ring
        _ = ((50 : ℚ) / 37) ^ (i - 1 - l) * D := by rw [hpow_split]
    have hterm_gs : gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) * M0 := by
      have h1' : gsSqQ B l (by omega) * W l ≤ gsSqQ B l (by omega) * 1 :=
        mul_le_mul_of_nonneg_left hWl_le1 hsl_pos.le
      have h2' : gsSqQ B l (by omega) ≤ M0 := hgs l (by omega)
      have h3' : 1 * M0 ≤ ((50 : ℚ) / 37) ^ (i - 1 - l) * M0 :=
        mul_le_mul_of_nonneg_right hpow_ge1 hM0
      linarith
    have hq_mul : (q : ℚ) ^ 2 * gsMuQ B j l (by omega) (by omega) ^ 2 * (gsSqQ B l (by omega) * W l) ≤
        ((33 : ℚ) / 128 * gsMuQ B i j hik (by omega) ^ 2 + 33 / 16) * (gsSqQ B l (by omega) * W l) := by
      have ha : (q : ℚ) ^ 2 * gsMuQ B j l (by omega) (by omega) ^ 2 ≤ (q : ℚ) ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hmu_jl_sq (sq_nonneg _)
      have hb : ((q : ℚ) * gsMuQ B j l (by omega) (by omega)) ^ 2 ≤
          ((33 : ℚ) / 32 * gsMuQ B i j hik (by omega) ^ 2 + 33 / 4) * (1 / 4) := by
        rw [mul_pow]; exact ha.trans (mul_le_mul_of_nonneg_right hq_sq (by norm_num))
      have hc := mul_le_mul_of_nonneg_right hb hsw_pos.le
      rw [mul_pow] at hc
      linarith
    have hm_y := mul_le_mul_of_nonneg_right hyoung hsw_pos.le
    rw [mul_pow] at hm_y
    linarith
  · rw [minorB_rowUpdate_eq B hji hik q, bD_rowUpdate_eq B hji hik q (by omega)]
    exact hq

/-- Key elementary inequality for `delta = 99/100` potential bound: `2 * 99^69 < 100^69`. -/
theorem pow99_lt_pow100_half : 2 * (99 : Nat) ^ 69 < 100 ^ 69 := by
  have h1 : 126 * (99 : Nat) ^ 23 < 100 * 100 ^ 23 := by norm_num
  have h2 : (126 * 99 ^ 23) ^ 3 < (100 * 100 ^ 23) ^ 3 := Nat.pow_lt_pow_left h1 (by decide)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h2
  have h3 : 2 * (100 ^ 3 : Nat) < 126 ^ 3 := by norm_num
  have h4 : 2 * (100 ^ 3 * 99 ^ 69) < 126 ^ 3 * 99 ^ 69 := by
    have hp := Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (n := 69) (by decide : 0 < 99))
    rwa [Nat.mul_assoc] at hp
  have h5 : 100 ^ 3 * (2 * 99 ^ 69) < 100 ^ 3 * 100 ^ 69 := by
    have hl : 100 ^ 3 * (2 * 99 ^ 69) = 2 * (100 ^ 3 * 99 ^ 69) := by ring
    rw [hl]; exact h4.trans h2
  exact Nat.lt_of_mul_lt_mul_left h5

/-- Parametric potential swap-count bound for `δ = 99/100`:
if `0 < m`, `1 ≤ phi'`, `phi ≤ 2^m`, and `100^swaps * phi' ≤ 99^swaps * phi`,
then `swaps ≤ 69 * m`. -/
theorem lll_swaps_le_of_pow2_bound {m swaps : Nat} {phi phi' : Int}
    (hm : 0 < m) (h1 : 1 ≤ phi') (hhi : phi ≤ 2 ^ m)
    (hdec : (100 : Int) ^ swaps * phi' ≤ (99 : Int) ^ swaps * phi) :
    swaps ≤ 69 * m := by
  by_contra hgt
  have hge : 69 * m < swaps := by omega
  have hpow_int : (2 : Int) ^ m * (99 : Int) ^ (69 * m) < (100 : Int) ^ (69 * m) := by
    have hstep : (2 : Int) * (99 : Int) ^ 69 < (100 : Int) ^ 69 := by
      exact_mod_cast pow99_lt_pow100_half
    have hpow_all : ∀ n : Nat, 0 < n → ((2 : Int) * 99 ^ 69) ^ n < ((100 : Int) ^ 69) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n' ih =>
        cases n' with
        | zero => simpa using hstep
        | succ k =>
          rw [pow_succ, pow_succ]
          exact mul_lt_mul'' (ih (by omega)) hstep (by positivity) (by positivity)
    have h := hpow_all m hm
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    exact h
  have hpos99 : (0 : Int) < (99 : Int) ^ (swaps - 69 * m) := pow_pos (by decide) _
  have hA : (100 : Int) ^ (69 * m) * (99 : Int) ^ (swaps - 69 * m) ≤ (100 : Int) ^ swaps := by
    have hsplit : swaps = 69 * m + (swaps - 69 * m) := by omega
    conv_rhs => rw [hsplit, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) _)
      (pow_nonneg (by decide) _)
  have hB : (100 : Int) ^ swaps ≤ (99 : Int) ^ swaps * (2 : Int) ^ m := by
    have h1' : (100 : Int) ^ swaps * 1 ≤ (100 : Int) ^ swaps * phi' :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg (by decide) _)
    have h2' : (99 : Int) ^ swaps * phi ≤ (99 : Int) ^ swaps * (2 : Int) ^ m :=
      mul_le_mul_of_nonneg_left hhi (pow_nonneg (by decide) _)
    rw [mul_one] at h1'; exact h1'.trans (hdec.trans h2')
  have hC : (99 : Int) ^ swaps = (99 : Int) ^ (69 * m) * (99 : Int) ^ (swaps - 69 * m) := by
    conv_lhs => rw [show swaps = 69 * m + (swaps - 69 * m) by omega, pow_add]
  have hmono : (100 : Int) ^ (69 * m) * (99 : Int) ^ (swaps - 69 * m) ≤
      (2 : Int) ^ m * (99 : Int) ^ (69 * m) * (99 : Int) ^ (swaps - 69 * m) := by
    rw [hC] at hB
    have hr : (99 : Int) ^ (69 * m) * (99 : Int) ^ (swaps - 69 * m) * (2 : Int) ^ m =
        (2 : Int) ^ m * (99 : Int) ^ (69 * m) * (99 : Int) ^ (swaps - 69 * m) := by ring
    exact hA.trans (hB.trans_eq hr)
  exact not_lt_of_ge hmono (mul_lt_mul_of_pos_right hpow_int hpos99)

/-- Potential swap-count bound for `dim-33` (`k ≤ 33, M0 ≤ 2^59`, `∑_{m=1}^{32} 59*m = 31152`):
if `1 ≤ phi'`, `phi ≤ 2^31152`, and `100^swaps * phi' ≤ 99^swaps * phi`,
then `swaps ≤ 2149488` (`69 * 31152`). -/
theorem lll_swaps_le_2149488 {swaps : Nat} {phi phi' : Int}
    (h1 : 1 ≤ phi') (hhi : phi ≤ 2 ^ 31152)
    (hdec : (100 : Int) ^ swaps * phi' ≤ (99 : Int) ^ swaps * phi) :
    swaps ≤ 2149488 :=
  lll_swaps_le_of_pow2_bound (m := 31152) (by omega) h1 hhi hdec

/-- Potential swap-count bound for `dim-28` (`k ≤ 28, M0 ≤ 2^51`):
if `1 ≤ phi'`, `phi ≤ 2^19278`, and `100^swaps * phi' ≤ 99^swaps * phi`,
then `swaps ≤ 1330182` (`69 * 19278`). -/
theorem lll_swaps_le_1330182 {swaps : Nat} {phi phi' : Int}
    (h1 : 1 ≤ phi') (hhi : phi ≤ 2 ^ 19278)
    (hdec : (100 : Int) ^ swaps * phi' ≤ (99 : Int) ^ swaps * phi) :
    swaps ≤ 1330182 := by
  by_contra hgt
  have hge : 1330183 ≤ swaps := by omega
  have hpow_int : (2 : Int) ^ 19278 * (99 : Int) ^ 1330182 < (100 : Int) ^ 1330182 := by
    have hstep : (2 : Int) * (99 : Int) ^ 69 < (100 : Int) ^ 69 := by exact_mod_cast pow99_lt_pow100_half
    have hpow_all : ∀ n : Nat, 0 < n → ((2 : Int) * 99 ^ 69) ^ n < ((100 : Int) ^ 69) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n' ih =>
        cases n' with
        | zero => simpa using hstep
        | succ k =>
          rw [pow_succ, pow_succ]
          exact mul_lt_mul'' (ih (by omega)) hstep (by positivity) (by positivity)
    have h19278 := hpow_all 19278 (by omega)
    rw [mul_pow, ← pow_mul, ← pow_mul, show 69 * 19278 = 1330182 by decide] at h19278
    exact h19278
  have hpos99 : (0 : Int) < (99 : Int) ^ (swaps - 1330182) := pow_pos (by decide) _
  have hA : (100 : Int) ^ 1330182 * (99 : Int) ^ (swaps - 1330182) ≤ (100 : Int) ^ swaps := by
    have hsplit : swaps = 1330182 + (swaps - 1330182) := by omega
    conv_rhs => rw [hsplit, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) _) (pow_nonneg (by decide) _)
  have hB : (100 : Int) ^ swaps ≤ (99 : Int) ^ swaps * (2 : Int) ^ 19278 := by
    have h1' : (100 : Int) ^ swaps * 1 ≤ (100 : Int) ^ swaps * phi' :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg (by decide) _)
    have h2' : (99 : Int) ^ swaps * phi ≤ (99 : Int) ^ swaps * (2 : Int) ^ 19278 :=
      mul_le_mul_of_nonneg_left hhi (pow_nonneg (by decide) _)
    rw [mul_one] at h1'; exact h1'.trans (hdec.trans h2')
  have hC : (99 : Int) ^ swaps = (99 : Int) ^ 1330182 * (99 : Int) ^ (swaps - 1330182) := by
    conv_lhs => rw [show swaps = 1330182 + (swaps - 1330182) by omega, pow_add]
  have hmono : (100 : Int) ^ 1330182 * (99 : Int) ^ (swaps - 1330182) ≤
      (2 : Int) ^ 19278 * (99 : Int) ^ 1330182 * (99 : Int) ^ (swaps - 1330182) := by
    rw [hC] at hB
    have hr : (99 : Int) ^ 1330182 * (99 : Int) ^ (swaps - 1330182) * (2 : Int) ^ 19278 =
        (2 : Int) ^ 19278 * (99 : Int) ^ 1330182 * (99 : Int) ^ (swaps - 1330182) := by ring
    exact hA.trans (hB.trans_eq hr)
  have hmul_lt := mul_lt_mul_of_pos_right hpow_int hpos99
  exact not_lt_of_ge hmono hmul_lt

/-- Potential swap-count bound: if `1 ≤ phi'`, `phi ≤ 2^5280`, and `100^swaps * phi' ≤ 99^swaps * phi`,
then `swaps ≤ 364320`. -/
theorem lll_swaps_le_364320 {swaps : Nat} {phi phi' : Int}
    (h1 : 1 ≤ phi') (hhi : phi ≤ 2 ^ 5280)
    (hdec : (100 : Int) ^ swaps * phi' ≤ (99 : Int) ^ swaps * phi) :
    swaps ≤ 364320 := by
  by_contra hgt
  have hge : 364321 ≤ swaps := by omega
  have hpow_int : (2 : Int) ^ 5280 * (99 : Int) ^ 364320 < (100 : Int) ^ 364320 := by
    have hstep : (2 : Int) * (99 : Int) ^ 69 < (100 : Int) ^ 69 := by exact_mod_cast pow99_lt_pow100_half
    have hpow_all : ∀ n : Nat, 0 < n → ((2 : Int) * 99 ^ 69) ^ n < ((100 : Int) ^ 69) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n' ih =>
        cases n' with
        | zero => simpa using hstep
        | succ k =>
          rw [pow_succ, pow_succ]
          exact mul_lt_mul'' (ih (by omega)) hstep (by positivity) (by positivity)
    have h5280 := hpow_all 5280 (by omega)
    rw [mul_pow, ← pow_mul, ← pow_mul, show 69 * 5280 = 364320 by decide] at h5280
    exact h5280
  have hpos99 : (0 : Int) < (99 : Int) ^ (swaps - 364320) := pow_pos (by decide) _
  have hA : (100 : Int) ^ 364320 * (99 : Int) ^ (swaps - 364320) ≤ (100 : Int) ^ swaps := by
    have hsplit : swaps = 364320 + (swaps - 364320) := by omega
    conv_rhs => rw [hsplit, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) _) (pow_nonneg (by decide) _)
  have hB : (100 : Int) ^ swaps ≤ (99 : Int) ^ swaps * (2 : Int) ^ 5280 := by
    have h1' : (100 : Int) ^ swaps * 1 ≤ (100 : Int) ^ swaps * phi' :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg (by decide) _)
    have h2' : (99 : Int) ^ swaps * phi ≤ (99 : Int) ^ swaps * (2 : Int) ^ 5280 :=
      mul_le_mul_of_nonneg_left hhi (pow_nonneg (by decide) _)
    rw [mul_one] at h1'; exact h1'.trans (hdec.trans h2')
  have hC : (99 : Int) ^ swaps = (99 : Int) ^ 364320 * (99 : Int) ^ (swaps - 364320) := by
    conv_lhs => rw [show swaps = 364320 + (swaps - 364320) by omega, pow_add]
  have hmono : (100 : Int) ^ 364320 * (99 : Int) ^ (swaps - 364320) ≤
      (2 : Int) ^ 5280 * (99 : Int) ^ 364320 * (99 : Int) ^ (swaps - 364320) := by
    rw [hC] at hB
    have hr : (99 : Int) ^ 364320 * (99 : Int) ^ (swaps - 364320) * (2 : Int) ^ 5280 =
        (2 : Int) ^ 5280 * (99 : Int) ^ 364320 * (99 : Int) ^ (swaps - 364320) := by ring
    exact hA.trans (hB.trans_eq hr)
  have hmul_lt := mul_lt_mul_of_pos_right hpow_int hpos99
  exact not_lt_of_ge hmono hmul_lt

end HermiteSVP.Gen
