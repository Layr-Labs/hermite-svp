import Submission.Math.GramSchmidt

/-!
# Uniform Bit-Width and Swap-Count Bounds for Native `dim-8` LLL

All intermediate integers in `compute_bareiss`, size reduction, and Lovász checks
stay strictly inside `[-2^639, 2^639 - 1]` (10 signed 64-bit limbs), and all outer-loop
basis entries stay strictly inside `[-2^21, 2^21]` (`< 2^63`, 1 signed 64-bit word).
-/

namespace HermiteSVP.LLL.Math

open scoped BigOperators

/-- Signed 10-limb (`640`-bit) integer range: `[-2^639, 2^639 - 1]`. -/
def Fits10 (x : Int) : Prop :=
  -(2 : Int) ^ 639 ≤ x ∧ x < (2 : Int) ^ 639

/-- Signed 1-limb (`64`-bit) integer range: `[-2^63, 2^63 - 1]`. -/
def Fits1 (x : Int) : Prop :=
  -(2 : Int) ^ 63 ≤ x ∧ x < (2 : Int) ^ 63

lemma fits10_of_abs_lt {x : Int} (h : |x| < (2 : Int) ^ 639) : Fits10 x :=
  ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2⟩

lemma fits1_of_abs_lt {x : Int} (h : |x| < (2 : Int) ^ 63) : Fits1 x :=
  ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2⟩

lemma fits10_of_abs_lt_pow {x : Int} {e : Nat} (he : e ≤ 639) (h : |x| < (2 : Int) ^ e) :
    Fits10 x := by
  have hp : (2 : Int) ^ e ≤ (2 : Int) ^ 639 := pow_le_pow_right₀ (by norm_num) he
  exact fits10_of_abs_lt (lt_of_lt_of_le h hp)

/-- Initial eligible input at `p ≤ 8` has `‖b_j‖² < 2^39` and `‖b*_j‖² < 2^39`. -/
lemma initial_normSq_lt {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 8) {B : Basis k}
    (hB : RiscvDimensionInput p B) :
    (∀ j : Fin k, normSq (col B j) < (2 : ℝ) ^ 39) ∧
    (∀ j : Fin k, normSq (gs B j) < (2 : ℝ) ^ 39) := by
  have hbits : riscvDimensionEntryBits p ≤ 18 := by
    by_cases hp0 : p = 0
    · subst hp0; decide
    · interval_cases p <;> decide
  have hcol : ∀ j : Fin k, normSq (col B j) < (2 : ℝ) ^ 39 := by
    intro j
    rw [normSq_col_eq]
    have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hbits
    have hterm : ∀ r : Fin k, (B r j) ^ 2 < (2 : Int) ^ 36 := by
      intro r
      have h1 : (B r j).natAbs < 2 ^ 18 := (hB.2 r j).trans_le hpow
      have h2 : |B r j| < (2 : Int) ^ 18 := by rw [← Int.natCast_natAbs]; exact_mod_cast h1
      rw [← sq_abs]
      nlinarith [abs_nonneg (B r j)]
    have hsum : squaredNorm (fun r => B r j) < (2 : Int) ^ 39 := by
      by_cases hk0 : k = 0
      · subst hk0; simp [squaredNorm]
      · have hle : squaredNorm (fun r => B r j) ≤ ∑ _r : Fin k, ((2 : Int) ^ 36 - 1) :=
          Finset.sum_le_sum fun r _ => by have := hterm r; linarith
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
        have hk8 : (k : Int) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
        nlinarith
    exact_mod_cast hsum
  exact ⟨hcol, fun j => lt_of_le_of_lt (normSq_gs_le_col B hB.1 j) (hcol j)⟩

/-- From `∀ l, ‖b*_l‖² < 2^39`, every leading Gram determinant satisfies `gramDet B p ≤ 2^(39 * p)`,
    and strict `<` when `0 < p`. -/
lemma gramDet_lt_pow_pos {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39) :
    ∀ (p : Nat) (_ : 0 < p) (_ : p ≤ k), gramDet B p < (2 : Int) ^ (39 * p) := by
  intro p hp0 hp
  have hreal : (gramDet B p : ℝ) < ((2 : ℝ) ^ 39) ^ p := by
    rw [gramDet_eq_prod_gs B hdet p hp]
    have hprod_lt : ∀ (s : Finset (Fin p)), s.Nonempty →
        ∏ l ∈ s, normSq (gs B ⟨l.val, Nat.lt_of_lt_of_le l.isLt hp⟩) < ∏ _l ∈ s, (2 : ℝ) ^ 39 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        by_cases hse : s.Nonempty
        · exact mul_lt_mul'' (hgs _) (ih hse) (normSq_nonneg _) (Finset.prod_nonneg fun _ _ => normSq_nonneg _)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hse]; simp [hgs _]
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp0⟩, Finset.mem_univ _⟩
    simpa using hprod_lt Finset.univ hne
  rw [← pow_mul] at hreal
  exact_mod_cast hreal

lemma gramDet_le_pow {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39) :
    ∀ (p : Nat) (_ : p ≤ k), gramDet B p ≤ (2 : Int) ^ (39 * p) := by
  intro p hp
  by_cases hp0 : p = 0
  · subst hp0; rw [gramDet_zero]; norm_num
  · exact (gramDet_lt_pow_pos B hdet hgs p (Nat.pos_of_ne_zero hp0) hp).le

/-- If column `m` is size-reduced (`|μ_{m, l}| ≤ 1/2` for all `l < m`) and `∀ l, ‖b*_l‖² < 2^39`
    (with `k ≤ 8`), then `‖b_m‖² < 2^41`! -/
lemma normSq_col_lt_of_sizeReduced {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39) (m : Fin k)
    (hsr : ∀ l : Fin k, l.val < m.val → 2 * |bareissFinal B m l| ≤ gramDet B (l.val + 1)) :
    normSq (col B m) < (2 : ℝ) ^ 41 := by
  rw [normSq_col_eq_gs_sum B hdet m]
  have hterm : ∀ l : Fin m.val,
      (mu B m ⟨l.val, Nat.lt_trans l.isLt m.isLt⟩) ^ 2 *
        normSq (gs B ⟨l.val, Nat.lt_trans l.isLt m.isLt⟩) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 39 := by
    intro l
    let lj : Fin k := ⟨l.val, Nat.lt_trans l.isLt m.isLt⟩
    have hmuHalf : |mu B m lj| ≤ 1 / 2 := by
      have h1 : (2 : ℝ) * |(bareissFinal B m lj : ℝ)| ≤ (gramDet B (l.val + 1) : ℝ) := by
        exact_mod_cast hsr lj l.isLt
      have hlam : (bareissFinal B m lj : ℝ) = (gramDet B (l.val + 1) : ℝ) * mu B m lj := by
        rw [bareissFinal_lower B (by dsimp [lj]; omega), bareissInt_mu B hdet m lj]
      have hdpos : (0 : ℝ) < (gramDet B (l.val + 1) : ℝ) := by
        exact_mod_cast gramDet_pos B hdet (by omega)
      rw [hlam, abs_mul, abs_of_pos hdpos] at h1
      nlinarith
    have hmuSq : (mu B m lj) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (mu B m lj)]
    have hgsLe : normSq (gs B lj) ≤ (2 : ℝ) ^ 39 := (hgs lj).le
    exact mul_le_mul hmuSq hgsLe (normSq_nonneg _) (by norm_num)
  have hsum : ∑ l : Fin m.val, (mu B m ⟨l.val, Nat.lt_trans l.isLt m.isLt⟩) ^ 2 *
      normSq (gs B ⟨l.val, Nat.lt_trans l.isLt m.isLt⟩) ≤ (m.val : ℝ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ 39) := by
    calc _ ≤ ∑ _l : Fin m.val, ((1 / 4 : ℝ) * (2 : ℝ) ^ 39) := Finset.sum_le_sum fun l _ => hterm l
      _ = _ := by simp
  have hm7 : (m.val : ℝ) ≤ 7 := by exact_mod_cast (show m.val ≤ 7 by omega)
  have hgsm : normSq (gs B m) < (2 : ℝ) ^ 39 := hgs m
  have hpow : (2 : ℝ) ^ 41 = 4 * (2 : ℝ) ^ 39 := by norm_num
  nlinarith

/-- Every entry of a column with `‖b_j‖² < 2^41` satisfies `|B r j| < 2^21` (fits easily in 1 signed 64-bit limb!). -/
lemma entry_abs_lt_of_normSq_lt {k : Nat} (B : Basis k) (j : Fin k)
    (hnorm : normSq (col B j) < (2 : ℝ) ^ 41) (r : Fin k) :
    |B r j| < (2 : Int) ^ 21 := by
  have hsq : ((B r j : ℝ)) ^ 2 ≤ normSq (col B j) := by
    rw [normSq_col_eq]
    have hle : (B r j) ^ 2 ≤ squaredNorm (fun t => B t j) :=
      Finset.single_le_sum (f := fun t => (B t j) ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ r)
    exact_mod_cast hle
  have hlt : ((B r j : ℝ)) ^ 2 < ((2 : ℝ) ^ 21) ^ 2 := by
    have : (2 : ℝ) ^ 41 < ((2 : ℝ) ^ 21) ^ 2 := by norm_num
    linarith
  have habsR : |(B r j : ℝ)| < (2 : ℝ) ^ 21 := by
    rw [← sq_abs] at hlt
    nlinarith [abs_nonneg (B r j : ℝ)]
  exact_mod_cast habsR

/-- Every Gram matrix entry `∑ r, B r i * B r j` has magnitude `< 2^41` (fits in 1 signed 64-bit limb!). -/
lemma gramEntry_abs_lt {k : Nat} (B : Basis k) (i j : Fin k)
    (hi : normSq (col B i) < (2 : ℝ) ^ 41) (hj : normSq (col B j) < (2 : ℝ) ^ 41) :
    |∑ r : Fin k, B r i * B r j| < (2 : Int) ^ 41 := by
  have hdot : |(∑ r : Fin k, B r i * B r j : ℝ)| = |dot (col B i) (col B j)| := by
    simp [dot, col]
  have hcs : |dot (col B i) (col B j)| ≤ Real.sqrt (normSq (col B i) * normSq (col B j)) :=
    abs_dot_le_sqrt _ _
  have hlt : Real.sqrt (normSq (col B i) * normSq (col B j)) < (2 : ℝ) ^ 41 := by
    rw [Real.sqrt_lt' (by positivity)]
    have : normSq (col B i) * normSq (col B j) < (2 : ℝ) ^ 41 * (2 : ℝ) ^ 41 :=
      mul_lt_mul'' hi hj (normSq_nonneg _) (normSq_nonneg _)
    linarith [sq ((2 : ℝ) ^ 41)]
  have hreal : |(∑ r : Fin k, B r i * B r j : Int)| < ((2 : Int) ^ 41 : Int) := by
    have hR : |((∑ r : Fin k, B r i * B r j : Int) : ℝ)| < (2 : ℝ) ^ 41 := by
      simpa only [Int.cast_sum, Int.cast_mul, hdot] using lt_of_le_of_lt hcs hlt
    exact_mod_cast hR
  exact hreal

/-- Every Bareiss minor `M^{(p)}[i, j]` for `p ≤ 7` has magnitude `< 2^(39*p + 41) ≤ 2^314`. -/
lemma bareissInt_abs_lt {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {p : Nat} (hp : p ≤ k) (i j : Fin k) :
    |bareissInt B p i j| < (2 : Int) ^ (39 * p + 41) := by
  have hd : (gramDet B p : ℝ) ≤ (2 : ℝ) ^ (39 * p) := by exact_mod_cast gramDet_le_pow B hdet hgs p hp
  have hdpos : (0 : ℝ) < (gramDet B p : ℝ) := by exact_mod_cast gramDet_pos B hdet hp
  have hsqrt : Real.sqrt (normSq (col B i) * normSq (col B j)) < (2 : ℝ) ^ 41 := by
    rw [Real.sqrt_lt' (by positivity)]
    have : normSq (col B i) * normSq (col B j) < (2 : ℝ) ^ 41 * (2 : ℝ) ^ 41 :=
      mul_lt_mul'' (hcol i) (hcol j) (normSq_nonneg _) (normSq_nonneg _)
    linarith [sq ((2 : ℝ) ^ 41)]
  have habs := bareissInt_abs_le B hdet hp i j
  have hmul : (gramDet B p : ℝ) * Real.sqrt (normSq (col B i) * normSq (col B j)) <
      (2 : ℝ) ^ (39 * p) * (2 : ℝ) ^ 41 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hsqrt hdpos) (mul_le_mul_of_nonneg_right hd (by positivity))
  have hreal : |(bareissInt B p i j : ℝ)| < (2 : ℝ) ^ (39 * p + 41) := by
    rw [pow_add]; exact lt_of_le_of_lt habs hmul
  exact_mod_cast hreal

/-- Every Bareiss elimination numerator `M[p,p]*M[i,j] - M[i,p]*M[p,j]` for `p + 1 < k ≤ 8` (so `p ≤ 6`)
    has magnitude `< 2^551 < 2^639` (fits cleanly in 10 signed limbs!). -/
lemma bareiss_num_fits10 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {p : Nat} (hp : p + 1 < k) (i j : Fin k) :
    Fits10 (bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j) ∧
    Fits10 (bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j) ∧
    Fits10 (bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j -
            bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j) := by
  have hp6 : p ≤ 6 := by omega
  have hle : 39 * p + 41 ≤ 275 := by omega
  have h1 : |bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩| < (2 : Int) ^ 275 :=
    lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) _ _) (pow_le_pow_right₀ (by norm_num) hle)
  have h2 : |bareissInt B p i j| < (2 : Int) ^ 275 :=
    lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) _ _) (pow_le_pow_right₀ (by norm_num) hle)
  have h3 : |bareissInt B p i ⟨p, by omega⟩| < (2 : Int) ^ 275 :=
    lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) _ _) (pow_le_pow_right₀ (by norm_num) hle)
  have h4 : |bareissInt B p ⟨p, by omega⟩ j| < (2 : Int) ^ 275 :=
    lt_of_lt_of_le (bareissInt_abs_lt B hdet hgs hcol (by omega) _ _) (pow_le_pow_right₀ (by norm_num) hle)
  have hp1 : |bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j| < (2 : Int) ^ 550 := by
    rw [abs_mul, show (550 : Nat) = 275 + 275 by decide, pow_add]
    exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  have hp2 : |bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j| < (2 : Int) ^ 550 := by
    rw [abs_mul, show (550 : Nat) = 275 + 275 by decide, pow_add]
    exact mul_lt_mul'' h3 h4 (abs_nonneg _) (abs_nonneg _)
  have hsub : |bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j -
      bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j| < (2 : Int) ^ 551 := by
    calc |bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j -
            bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j|
        ≤ |bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j| +
            |bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j| := abs_sub _ _
      _ < (2 : Int) ^ 550 + (2 : Int) ^ 550 := add_lt_add hp1 hp2
      _ = (2 : Int) ^ 551 := by rw [← mul_two, ← pow_succ]
  exact ⟨fits10_of_abs_lt_pow (by decide) hp1, fits10_of_abs_lt_pow (by decide) hp2,
         fits10_of_abs_lt_pow (by decide) hsub⟩

/-- All Lovász check intermediate values fit cleanly in 10 signed limbs (`< 2^560 < 2^639`). -/
lemma lovasz_fits10 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m) :
    let dprev := gramDet B (m - 1)
    let dm := gramDet B m
    let dnext := gramDet B (m + 1)
    let lam := bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩
    Fits10 (dnext * dprev) ∧ Fits10 (lam * lam) ∧ Fits10 (dnext * dprev + lam * lam) ∧
    Fits10 (1024 * (dnext * dprev + lam * lam)) ∧ Fits10 (dm * dm) ∧ Fits10 (1023 * (dm * dm)) := by
  intro dprev dm dnext lam
  have hdprev0 : 0 < dprev := gramDet_pos B hdet (by omega)
  have hdm0 : 0 < dm := gramDet_pos B hdet (by omega)
  have hdnext0 : 0 < dnext := gramDet_pos B hdet (by omega)
  have hdprev : dprev ≤ (2 : Int) ^ 234 :=
    le_trans (gramDet_le_pow B hdet hgs (m - 1) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdm : dm < (2 : Int) ^ 273 :=
    lt_of_lt_of_le (gramDet_lt_pow_pos B hdet hgs m (by omega) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdnext : dnext < (2 : Int) ^ 312 :=
    lt_of_lt_of_le (gramDet_lt_pow_pos B hdet hgs (m + 1) (by omega) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsr' : 2 * |lam| ≤ dm := hsr
  have hlam : |lam| < (2 : Int) ^ 273 :=
    lt_of_le_of_lt (by linarith [abs_nonneg lam] : |lam| ≤ dm) hdm
  have h1 : |dnext * dprev| < (2 : Int) ^ 546 := by
    rw [abs_of_pos (mul_pos hdnext0 hdprev0), show (546 : Nat) = 312 + 234 by decide, pow_add]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hdnext hdprev0) (mul_le_mul_of_nonneg_left hdprev (by positivity))
  have h2 : |lam * lam| < (2 : Int) ^ 546 := by
    rw [abs_mul, show (546 : Nat) = 273 + 273 by decide, pow_add]
    exact mul_lt_mul'' hlam hlam (abs_nonneg _) (abs_nonneg _)
  have h3 : |dnext * dprev + lam * lam| < (2 : Int) ^ 547 := by
    calc |dnext * dprev + lam * lam|
        ≤ |dnext * dprev| + |lam * lam| := abs_add_le _ _
      _ < (2 : Int) ^ 546 + (2 : Int) ^ 546 := add_lt_add h1 h2
      _ = (2 : Int) ^ 547 := by rw [← mul_two, ← pow_succ]
  have h4 : |1024 * (dnext * dprev + lam * lam)| < (2 : Int) ^ 557 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 1024),
        show (557 : Nat) = 10 + 547 by decide, pow_add, show (2 : Int) ^ 10 = 1024 by norm_num]
    exact mul_lt_mul_of_pos_left h3 (by norm_num)
  have h5 : |dm * dm| < (2 : Int) ^ 546 := by
    rw [abs_of_pos (mul_pos hdm0 hdm0), show (546 : Nat) = 273 + 273 by decide, pow_add]
    exact mul_lt_mul'' hdm hdm hdm0.le hdm0.le
  have h6 : |1023 * (dm * dm)| < (2 : Int) ^ 556 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 1023)]
    calc 1023 * |dm * dm|
        < 1023 * (2 : Int) ^ 546 := mul_lt_mul_of_pos_left h5 (by norm_num)
      _ ≤ 1024 * (2 : Int) ^ 546 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : Int) ^ 556 := by rw [show (556 : Nat) = 10 + 546 by decide, pow_add, show (2 : Int) ^ 10 = 1024 by norm_num]
  exact ⟨fits10_of_abs_lt_pow (by decide) h1, fits10_of_abs_lt_pow (by decide) h2,
         fits10_of_abs_lt_pow (by decide) h3, fits10_of_abs_lt_pow (by decide) h4,
         fits10_of_abs_lt_pow (by decide) h5, fits10_of_abs_lt_pow (by decide) h6⟩

/-- Initial potential bound: `lllPotential B < 2^1092` whenever `k ≤ 8` and `∀ l, ‖b*_l‖² < 2^39`. -/
lemma lllPotential_lt_pow {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39) :
    lllPotential B < (2 : Int) ^ 1092 := by
  unfold lllPotential
  have hsum : ∑ p : Fin (k - 1), 39 * (p.val + 1) ≤ 1092 := by
    have h1 : ∑ p : Fin (k - 1), 39 * (p.val + 1) = 39 * ∑ p : Fin (k - 1), (p.val + 1) := by
      rw [Finset.mul_sum]
    rw [h1]
    have h2 : ∑ p : Fin (k - 1), (p.val + 1) ≤ 28 := by
      have hk1 : k - 1 ≤ 7 := by omega
      interval_cases (k - 1) <;> decide
    omega
  by_cases hk2 : k ≤ 1
  · have h0 : k - 1 = 0 := by omega
    have hempty : IsEmpty (Fin (k - 1)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact one_lt_pow₀ (by norm_num) (by decide)
  · have hpos : 0 < k - 1 := by omega
    let p0 : Fin (k - 1) := ⟨0, hpos⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p0)]
    have hlt0 : gramDet B (p0.val + 1) < (2 : Int) ^ (39 * (p0.val + 1)) :=
      gramDet_lt_pow_pos B hdet hgs (p0.val + 1) (by omega) (by omega)
    have hrest : ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, gramDet B (p.val + 1) ≤
        ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, (2 : Int) ^ (39 * (p.val + 1)) := by
      have hle : ∀ s : Finset (Fin (k - 1)),
          ∏ p ∈ s, gramDet B (p.val + 1) ≤ ∏ p ∈ s, (2 : Int) ^ (39 * (p.val + 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (gramDet_le_pow B hdet hgs (a.val + 1) (by omega)) ih
            (Finset.prod_nonneg fun p _ => (gramDet_pos B hdet (by omega)).le) (by positivity)
      exact hle _
    have hrestPos : 0 < ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, gramDet B (p.val + 1) :=
      Finset.prod_pos fun p _ => gramDet_pos B hdet (by omega)
    have hlt1 : gramDet B (p0.val + 1) * ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, gramDet B (p.val + 1) <
        (2 : Int) ^ (39 * (p0.val + 1)) * ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, gramDet B (p.val + 1) :=
      mul_lt_mul_of_pos_right hlt0 hrestPos
    have hlt2 : (2 : Int) ^ (39 * (p0.val + 1)) * ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, gramDet B (p.val + 1) ≤
        (2 : Int) ^ (39 * (p0.val + 1)) * ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, (2 : Int) ^ (39 * (p.val + 1)) :=
      mul_le_mul_of_nonneg_left hrest (by positivity)
    have hlt : gramDet B (p0.val + 1) * ∏ p ∈ (Finset.univ : Finset (Fin (k - 1))).erase p0, gramDet B (p.val + 1) <
        ∏ p : Fin (k - 1), (2 : Int) ^ (39 * (p.val + 1)) := by
      have hcomb := Finset.mul_prod_erase Finset.univ (fun p : Fin (k - 1) => (2 : Int) ^ (39 * (p.val + 1))) (Finset.mem_univ p0)
      linarith
    rw [Finset.prod_pow_eq_pow_sum] at hlt
    exact lt_of_lt_of_le hlt (pow_le_pow_right₀ (by norm_num) hsum)

/-- Exact elementary swap bound for `δ = 1023/1024` via integer Bernoulli's inequality:
    `(a + 1)^n ≥ (a + n) * a^(n - 1)`, so `1024^194 ≥ 1217 * 1023^193`,
    and `1217^4 > 2 * 1023^4`, giving `2 * 1023^776 < 1024^776` and `MAX_SWAPS = 847,392`! -/
def MAX_SWAPS : Nat := 847392

private lemma int_bernoulli (a : Int) (ha : 0 ≤ a) :
    ∀ n : Nat, (a + (n + 1 : Int)) * a ^ n ≤ (a + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := int_bernoulli a ha n
    have h1 : (a + 1) * ((a + (n + 1 : Int)) * a ^ n) ≤ (a + 1) * (a + 1) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih (by omega)
    have h2 : (a + (n + 1 + 1 : Int)) * a ^ (n + 1) ≤ (a + 1) * ((a + (n + 1 : Int)) * a ^ n) := by
      have hdiff : (a + 1) * ((a + (n + 1 : Int)) * a ^ n) -
          (a + (n + 1 + 1 : Int)) * a ^ (n + 1) = (n + 1 : Int) * a ^ n := by
        rw [pow_succ]; ring
      have hnn : 0 ≤ (n + 1 : Int) * a ^ n := mul_nonneg (by positivity) (pow_nonneg ha n)
      linarith
    calc (a + (n + 1 + 1 : Int)) * a ^ (n + 1)
        ≤ (a + 1) * ((a + (n + 1 : Int)) * a ^ n) := h2
      _ ≤ (a + 1) * (a + 1) ^ (n + 1) := h1
      _ = (a + 1) ^ (n + 2) := (pow_succ' (a + 1) (n + 1)).symm

private lemma pow_mul_lt_of_base {a b : Int} {n m : Nat} (ha : 0 ≤ a) (hm : m ≠ 0)
    (h : (2 : Int) * a ^ n < b ^ n) : (2 : Int) ^ m * a ^ (n * m) < b ^ (n * m) := by
  have h2 : ((2 : Int) * a ^ n) ^ m < (b ^ n) ^ m :=
    pow_lt_pow_left₀ h (mul_nonneg (by norm_num) (pow_nonneg ha n)) hm
  rwa [mul_pow, ← pow_mul, ← pow_mul] at h2

private lemma swap_step_base {a b c : Int} {n k e1 e2 : Nat}
    (ha : 0 < a) (hc : 0 ≤ c) (hbern : c * a ^ n ≤ b ^ (n + 1))
    (hk : (2 : Int) * a ^ k < c ^ k) (he1 : (n + 1) * k = e1) (he2 : k + n * k = e2)
    (heq : e1 = e2) :
    (2 : Int) * a ^ e1 < b ^ e1 := by
  have hpow : (c * a ^ n) ^ k ≤ (b ^ (n + 1)) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hc (pow_nonneg ha.le n)) hbern k
  rw [mul_pow, ← pow_mul, ← pow_mul, he1] at hpow
  have hlt : (2 : Int) * a ^ k * a ^ (n * k) < c ^ k * a ^ (n * k) :=
    mul_lt_mul_of_pos_right hk (pow_pos ha _)
  rw [mul_assoc, ← pow_add, he2, ← heq] at hlt
  exact lt_of_lt_of_le hlt hpow

lemma swap_bound_pow : (2 : Int) ^ 1092 * (1023 : Int) ^ MAX_SWAPS < (1024 : Int) ^ MAX_SWAPS := by
  have hbern := int_bernoulli 1023 (by norm_num) 193
  have hbern' : (1217 : Int) * (1023 : Int) ^ 193 ≤ (1024 : Int) ^ 194 := by
    convert hbern using 1 <;> norm_num
  have h1 : (2 : Int) * (1023 : Int) ^ 776 < (1024 : Int) ^ 776 :=
    swap_step_base (a := 1023) (b := 1024) (c := 1217) (n := 193) (k := 4) (e1 := 776) (e2 := 776)
      (by norm_num) (by norm_num) hbern' (by norm_num) (by decide) (by decide) rfl
  have h2 := pow_mul_lt_of_base (a := 1023) (b := 1024) (n := 776) (m := 1092)
    (by norm_num) (by decide) h1
  rwa [show (776 * 1092 : Nat) = MAX_SWAPS by decide] at h2

/-- If `s` swaps have occurred from an initial basis with potential `< 2^1092` (each shrinking
    potential by `< 1023 / 1024`), then `s < MAX_SWAPS = 847,392`! -/
lemma swaps_lt_max {s : Nat} {D0 Ds : Int} (hD0 : D0 < (2 : Int) ^ 1092) (hDs : 1 ≤ Ds)
    (hshrink : (1024 : Int) ^ s * Ds ≤ (1023 : Int) ^ s * D0) : s < MAX_SWAPS := by
  by_contra hge
  push Not at hge
  have hpow : (2 : Int) ^ 1092 * (1023 : Int) ^ s < (1024 : Int) ^ s := by
    have hbase := swap_bound_pow
    have hdiff : (1023 : Int) ^ (s - MAX_SWAPS) ≤ (1024 : Int) ^ (s - MAX_SWAPS) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h1 : (2 : Int) ^ 1092 * (1023 : Int) ^ MAX_SWAPS * (1023 : Int) ^ (s - MAX_SWAPS) <
        (1024 : Int) ^ MAX_SWAPS * (1023 : Int) ^ (s - MAX_SWAPS) :=
      mul_lt_mul_of_pos_right hbase (by positivity)
    have h2 : (1024 : Int) ^ MAX_SWAPS * (1023 : Int) ^ (s - MAX_SWAPS) ≤
        (1024 : Int) ^ MAX_SWAPS * (1024 : Int) ^ (s - MAX_SWAPS) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hmul : (2 : Int) ^ 1092 * (1023 : Int) ^ MAX_SWAPS * (1023 : Int) ^ (s - MAX_SWAPS) <
        (1024 : Int) ^ MAX_SWAPS * (1024 : Int) ^ (s - MAX_SWAPS) := lt_of_lt_of_le h1 h2
    rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hge] at hmul
    exact hmul
  have h1 : (1024 : Int) ^ s ≤ (1024 : Int) ^ s * Ds :=
    le_mul_of_one_le_right (by positivity) hDs
  have h2 : (1023 : Int) ^ s * D0 < (1023 : Int) ^ s * (2 : Int) ^ 1092 :=
    mul_lt_mul_of_pos_left hD0 (by positivity)
  linarith

/-! ## Size-Reduction Intermediate Bounds (`< 2^420 < 2^639`) -/

/-- Exact nearest-integer rounding division matching `bi_round_div(a, d)` (`d > 0`):
    for `a ≥ 0`, `(2a + d) / (2d)`; for `a < 0`, `-((2(-a) + d) / (2d))`. -/
def roundDiv (a d : Int) : Int :=
  if 0 ≤ a then (2 * a + d) / (2 * d) else -((2 * (-a) + d) / (2 * d))

lemma roundDiv_spec {a d : Int} (hd : 0 < d) :
    2 * |a - roundDiv a d * d| ≤ d ∧ |roundDiv a d| * d ≤ |a| + d := by
  by_cases ha : 0 ≤ a
  · simp only [roundDiv, ha, ite_true]
    set q := (2 * a + d) / (2 * d)
    have h2d : 0 < 2 * d := by omega
    have hmod_ge : 0 ≤ (2 * a + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (2 * a + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
    have hdiv := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have h2qd : 2 * (q * d) = 2 * d * ((2 * a + d) / (2 * d)) := by dsimp [q]; ring
    constructor
    · have habs : |2 * (a - q * d)| ≤ d := by rw [abs_le]; omega
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)] at habs
    · rw [abs_of_nonneg hq_nonneg, abs_of_nonneg ha]; omega
  · push Not at ha
    simp only [roundDiv, show ¬ (0 ≤ a) by omega, ite_false]
    set q := (2 * (-a) + d) / (2 * d)
    have h2d : 0 < 2 * d := by omega
    have hmod_ge : 0 ≤ (2 * (-a) + d) % (2 * d) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (2 * (-a) + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
    have hdiv := Int.mul_ediv_add_emod (2 * (-a) + d) (2 * d)
    have hq_nonneg : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
    have h2qd : 2 * (q * d) = 2 * d * ((2 * (-a) + d) / (2 * d)) := by dsimp [q]; ring
    constructor
    · have hneg : a - -q * d = a + q * d := by ring
      rw [hneg]
      have habs : |2 * (a + q * d)| ≤ d := by rw [abs_le]; omega
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)] at habs
    · rw [abs_neg, abs_of_nonneg hq_nonneg, abs_of_neg ha]; omega

lemma roundDiv_real_abs_sub {a d : Int} (hd : 0 < d) :
    |(a : ℝ) / (d : ℝ) - (roundDiv a d : ℝ)| ≤ 1 / 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have h1 := (roundDiv_spec hd (a := a)).1
  have h1R : (2 : ℝ) * |(a : ℝ) - (roundDiv a d : ℝ) * (d : ℝ)| ≤ (d : ℝ) := by
    exact_mod_cast h1
  have h2 : |(a : ℝ) / (d : ℝ) - (roundDiv a d : ℝ)| =
      |(a : ℝ) - (roundDiv a d : ℝ) * (d : ℝ)| / (d : ℝ) := by
    rw [show (a : ℝ) / (d : ℝ) - (roundDiv a d : ℝ) =
        ((a : ℝ) - (roundDiv a d : ℝ) * (d : ℝ)) / (d : ℝ) by field_simp]
    rw [abs_div, abs_of_pos hdR]
  rw [h2, div_le_iff₀ hdR]
  linarith

private lemma abs_int_lt_pow_of_real {x : Int} {e : Nat}
    (h : |(x : ℝ)| < (((2 : Int) ^ e : Int) : ℝ)) : |x| < (2 : Int) ^ e := by
  have h1 : ((|x| : Int) : ℝ) < (((2 : Int) ^ e : Int) : ℝ) := by
    rw [Int.cast_abs]; exact h
  exact Int.cast_lt.mp h1

private lemma int_lt_ipow_real {x : Int} {e1 e2 : Nat} (h : x < (2 : Int) ^ e1)
    (he : e1 ≤ e2) : (x : ℝ) < (((2 : Int) ^ e2 : Int) : ℝ) :=
  Int.cast_lt.mpr (lt_of_lt_of_le h (pow_le_pow_right₀ (by norm_num) he))

private lemma real_mul_lt_ipow {a b : ℝ} {e1 e2 e3 : Nat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a < (((2 : Int) ^ e1 : Int) : ℝ)) (h2 : b < (((2 : Int) ^ e2 : Int) : ℝ))
    (he : e1 + e2 = e3) :
    a * b < (((2 : Int) ^ e3 : Int) : ℝ) := by
  have hprod : (((2 : Int) ^ e1 : Int) : ℝ) * (((2 : Int) ^ e2 : Int) : ℝ) =
      (((2 : Int) ^ e3 : Int) : ℝ) := by
    rw [← Int.cast_mul, ← pow_add, he]
  rw [← hprod]
  exact mul_lt_mul'' h1 h2 ha hb

private lemma real_mul_half_lt_ipow {a b : ℝ} {e : Nat} (ha : 0 < a) (hb : b ≤ 1 / 2)
    (h1 : a < (((2 : Int) ^ e : Int) : ℝ)) : a * b < (((2 : Int) ^ e : Int) : ℝ) := by
  have h2 : a * b ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left hb ha.le
  have h3 : a * (1 / 2) < a := by linarith
  exact lt_trans (lt_of_le_of_lt h2 h3) h1

private lemma real_add_half_lt_ipow {x : ℝ} {e1 e2 : Nat}
    (h : x < (((2 : Int) ^ e1 : Int) : ℝ)) (he : e1 + 1 = e2) :
    x + 1 / 2 < (((2 : Int) ^ e2 : Int) : ℝ) := by
  have h1 : (1 : ℝ) ≤ (((2 : Int) ^ e1 : Int) : ℝ) := by
    have : (1 : Int) ≤ (2 : Int) ^ e1 := one_le_pow₀ (by norm_num)
    exact_mod_cast this
  have h2 : (((2 : Int) ^ e2 : Int) : ℝ) = (((2 : Int) ^ e1 : Int) : ℝ) * 2 := by
    rw [← he, pow_succ, Int.cast_mul]; norm_num
  linarith

private lemma real_sq_lt_ipow2 {x a : ℝ} {e1 e2 e3 : Nat}
    (hx : x ^ 2 ≤ a)
    (h1 : a < (((2 : Int) ^ e1 : Int) : ℝ) * (((2 : Int) ^ e2 : Int) : ℝ))
    (he : e1 + e2 < 2 * e3) :
    |x| < (((2 : Int) ^ e3 : Int) : ℝ) := by
  have hpowI : (2 : Int) ^ e1 * (2 : Int) ^ e2 < ((2 : Int) ^ e3) ^ 2 := by
    rw [← pow_add, ← pow_mul, mul_comm e3 2]
    exact pow_lt_pow_right₀ (by norm_num) he
  have hpowR : (((2 : Int) ^ e1 : Int) : ℝ) * (((2 : Int) ^ e2 : Int) : ℝ) <
      ((((2 : Int) ^ e3 : Int) : ℝ)) ^ 2 := by
    have := Int.cast_lt (R := ℝ).mpr hpowI
    simpa [Int.cast_mul, Int.cast_pow] using this
  have hsq : |x| ^ 2 < ((((2 : Int) ^ e3 : Int) : ℝ)) ^ 2 := by
    rw [sq_abs]
    exact lt_of_le_of_lt hx (lt_trans h1 hpowR)
  have hPpos : (0 : ℝ) ≤ (((2 : Int) ^ e3 : Int) : ℝ) := by
    have : (0 : Int) ≤ (2 : Int) ^ e3 := pow_nonneg (by norm_num) e3
    exact_mod_cast this
  have hnn : 0 ≤ |x| := abs_nonneg x
  nlinarith

/-- Lower bound on `‖b*_l‖²` for `l ≤ 6` (`k ≤ 8`): `1 < 2^234 * ‖b*_l‖²`. -/
lemma one_lt_pow234_mul_gs_normSq {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {l : Fin k} (hl : l.val ≤ 6) :
    (1 : ℝ) < (((2 : Int) ^ 234 : Int) : ℝ) * normSq (gs B l) := by
  have hgs_eq := gramDet_succ_real B hdet l.isLt
  have hdl1 : (1 : ℝ) ≤ (gramDet B (l.val + 1) : ℝ) := by
    have : (1 : Int) ≤ gramDet B (l.val + 1) := gramDet_pos B hdet (by omega)
    exact_mod_cast this
  have hdl_lt : (gramDet B l.val : ℝ) < (((2 : Int) ^ 234 : Int) : ℝ) := by
    by_cases hl0 : l.val = 0
    · rw [hl0, gramDet_zero]
      exact Int.cast_lt.mpr (one_lt_pow₀ (by norm_num) (by decide))
    · exact int_lt_ipow_real (gramDet_lt_pow_pos B hdet hgs l.val (by omega) (by omega)) (by omega)
  have hmul : (1 : ℝ) ≤ (gramDet B l.val : ℝ) * normSq (gs B l) := by
    have : (⟨l.val, l.isLt⟩ : Fin k) = l := Fin.eta l l.isLt
    rw [this] at hgs_eq
    exact hgs_eq ▸ hdl1
  have hlt2 : (gramDet B l.val : ℝ) * normSq (gs B l) < (((2 : Int) ^ 234 : Int) : ℝ) * normSq (gs B l) :=
    mul_lt_mul_of_pos_right hdl_lt (gs_normSq_pos B hdet l)
  exact lt_of_le_of_lt hmul hlt2

/-- Initial `|mu B m l| < 2^138` before size reduction of column `m` (`l < m < k ≤ 8`). -/
lemma mu_abs_lt_initial {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m l : Fin k} (hlm : l.val < m.val) (hbm : normSq (col B m) < (2 : ℝ) ^ 41) :
    |mu B m l| < (((2 : Int) ^ 138 : Int) : ℝ) := by
  have hpos := gs_normSq_pos B hdet l
  have hcs := cauchy_schwarz_sq (col B m) (gs B l)
  have hinv := one_lt_pow234_mul_gs_normSq B hdet hgs (l := l) (by omega)
  have hbm' : normSq (col B m) < (((2 : Int) ^ 41 : Int) : ℝ) := by
    rw [Int.cast_pow, Int.cast_ofNat]; exact hbm
  have h1 : (mu B m l) ^ 2 ≤ normSq (col B m) / normSq (gs B l) := by
    unfold mu
    rw [div_pow, div_le_div_iff₀ (pow_pos hpos 2) hpos]
    have : normSq (col B m) * normSq (gs B l) ^ 2 = (normSq (col B m) * normSq (gs B l)) * normSq (gs B l) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hcs hpos.le
  have h2 : normSq (col B m) / normSq (gs B l) < (((2 : Int) ^ 41 : Int) : ℝ) * (((2 : Int) ^ 234 : Int) : ℝ) := by
    rw [div_lt_iff₀ hpos, mul_assoc]
    have h4 : normSq (col B m) < (((2 : Int) ^ 41 : Int) : ℝ) * 1 := by rw [mul_one]; exact hbm'
    have h41pos : (0 : ℝ) < (((2 : Int) ^ 41 : Int) : ℝ) :=
      Int.cast_pos.mpr (pow_pos (by norm_num) 41)
    have h5 : (((2 : Int) ^ 41 : Int) : ℝ) * 1 < (((2 : Int) ^ 41 : Int) : ℝ) * ((((2 : Int) ^ 234 : Int) : ℝ) * normSq (gs B l)) :=
      mul_lt_mul_of_pos_left hinv h41pos
    exact lt_trans h4 h5
  exact real_sq_lt_ipow2 h1 h2 (by decide)

/-- One size-reduction step `j → j - 1` doubles the `|mu|` bound at most by `2`. -/
lemma sr_mu_step {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    {m j : Fin k} (hjm : j.val < m.val) (q : Int) {E : Nat}
    (hprev : ∀ l : Fin k, l.val ≤ j.val → |mu B m l| < (((2 : Int) ^ E : Int) : ℝ))
    (hred_j : ∀ l : Fin k, l.val < j.val → |mu B j l| ≤ 1 / 2)
    (hq : |(q : ℝ) - mu B m j| ≤ 1 / 2) :
    let B' := sizeReduceCol B m j q
    |mu B' m j| ≤ 1 / 2 ∧
    (∀ l : Fin k, l.val < j.val → |mu B' m l| < (((2 : Int) ^ (E + 1) : Int) : ℝ)) := by
  dsimp only
  constructor
  · rw [mu_sizeReduceCol_self B hdet hjm q, mu_self B hdet j, mul_one, abs_sub_comm]
    exact hq
  · intro l hlj
    rw [mu_sizeReduceCol_self B hdet hjm q]
    have hml : |mu B m l| < (((2 : Int) ^ E : Int) : ℝ) := hprev l (Nat.le_of_lt hlj)
    have hmj : |mu B m j| < (((2 : Int) ^ E : Int) : ℝ) := hprev j le_rfl
    have hq_abs : |(q : ℝ)| < (((2 : Int) ^ E : Int) : ℝ) + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (q : ℝ) (mu B m j)
      linarith
    have hjl : |mu B j l| ≤ 1 / 2 := hred_j l hlj
    have h2E : (1 : ℝ) ≤ (((2 : Int) ^ E : Int) : ℝ) := by
      have : (1 : Int) ≤ (2 : Int) ^ E := one_le_pow₀ (by norm_num)
      exact_mod_cast this
    have hprod : |(q : ℝ) * mu B j l| ≤ ((((2 : Int) ^ E : Int) : ℝ) + 1 / 2) * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul hq_abs.le hjl (abs_nonneg _) (by linarith)
    have hsub : |mu B m l - (q : ℝ) * mu B j l| ≤ |mu B m l| + |(q : ℝ) * mu B j l| :=
      abs_sub _ _
    have hnext : (((2 : Int) ^ (E + 1) : Int) : ℝ) = (((2 : Int) ^ E : Int) : ℝ) * 2 := by
      rw [pow_succ, Int.cast_mul]; norm_num
    linarith

/-- All 10-limb values appearing in one iteration of `sr_loop` fit strictly inside `Fits10` (`< 2^420 < 2^639`). -/
lemma sr_fits10 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m j : Fin k} (hjm : j.val < m.val)
    (hmu_m : ∀ l : Fin k, l.val ≤ j.val → |mu B m l| < (((2 : Int) ^ 144 : Int) : ℝ))
    (hred_j : ∀ l : Fin k, l.val < j.val → |mu B j l| ≤ 1 / 2) :
    let d := bareissFinal B j j
    let a := bareissFinal B m j
    let q := roundDiv a d
    0 < d ∧
    Fits10 d ∧ Fits10 (2 * d) ∧
    Fits10 a ∧ Fits10 (2 * |a| + d) ∧
    Fits10 q ∧
    (∀ l : Fin k, l.val ≤ j.val →
      Fits10 (bareissFinal B m l) ∧
      Fits10 (bareissFinal B j l) ∧
      Fits10 (q * bareissFinal B j l) ∧
      Fits10 (bareissFinal B m l - q * bareissFinal B j l)) := by
  dsimp only
  have hd_eq : bareissFinal B j j = gramDet B (j.val + 1) := bareissFinal_diag B j
  have hd_pos : 0 < bareissFinal B j j := by rw [hd_eq]; exact gramDet_pos B hdet (by omega)
  have hd_lt : bareissFinal B j j < (2 : Int) ^ 273 := by
    rw [hd_eq]
    exact lt_of_lt_of_le (gramDet_lt_pow_pos B hdet hgs (j.val + 1) (by omega) (by omega))
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hml_lt : ∀ l : Fin k, l.val ≤ j.val → |bareissFinal B m l| < (2 : Int) ^ 417 := by
    intro l hlj
    have hlm : l.val ≤ m.val := Nat.le_trans hlj (Nat.le_of_lt hjm)
    have hreal : (bareissFinal B m l : ℝ) = (gramDet B (l.val + 1) : ℝ) * mu B m l := by
      rw [bareissFinal_lower B hlm, bareissInt_mu B hdet m l]
    have hdl_pos : (0 : ℝ) < (gramDet B (l.val + 1) : ℝ) :=
      Int.cast_pos.mpr (gramDet_pos B hdet (by omega))
    have hdl_lt : (gramDet B (l.val + 1) : ℝ) < (((2 : Int) ^ 273 : Int) : ℝ) :=
      int_lt_ipow_real (gramDet_lt_pow_pos B hdet hgs (l.val + 1) (by omega) (by omega)) (by omega)
    have habsR : |(bareissFinal B m l : ℝ)| < (((2 : Int) ^ 417 : Int) : ℝ) := by
      rw [hreal, abs_mul, abs_of_pos hdl_pos]
      exact real_mul_lt_ipow hdl_pos.le (abs_nonneg _) hdl_lt (hmu_m l hlj) (by decide)
    exact abs_int_lt_pow_of_real habsR
  have hjl_le : ∀ l : Fin k, l.val ≤ j.val → |bareissFinal B j l| < (2 : Int) ^ 273 := by
    intro l hlj
    by_cases heq : l.val = j.val
    · have hljeq : l = j := Fin.ext heq
      rw [hljeq, abs_of_pos hd_pos]; exact hd_lt
    · have hlt : l.val < j.val := by omega
      have hreal : (bareissFinal B j l : ℝ) = (gramDet B (l.val + 1) : ℝ) * mu B j l := by
        rw [bareissFinal_lower B hlj, bareissInt_mu B hdet j l]
      have hdl_pos : (0 : ℝ) < (gramDet B (l.val + 1) : ℝ) :=
        Int.cast_pos.mpr (gramDet_pos B hdet (by omega))
      have hdl_lt : (gramDet B (l.val + 1) : ℝ) < (((2 : Int) ^ 273 : Int) : ℝ) :=
        int_lt_ipow_real (gramDet_lt_pow_pos B hdet hgs (l.val + 1) (by omega) (by omega)) (by omega)
      have habsR : |(bareissFinal B j l : ℝ)| < (((2 : Int) ^ 273 : Int) : ℝ) := by
        rw [hreal, abs_mul, abs_of_pos hdl_pos]
        exact real_mul_half_lt_ipow hdl_pos (hred_j l hlt) hdl_lt
      exact abs_int_lt_pow_of_real habsR
  have hq_lt : |roundDiv (bareissFinal B m j) (bareissFinal B j j)| < (2 : Int) ^ 145 := by
    have hmu_eq : (bareissFinal B m j : ℝ) / (bareissFinal B j j : ℝ) = mu B m j := by
      rw [bareissFinal_lower B (Nat.le_of_lt hjm), bareissInt_mu B hdet m j, hd_eq]
      have hpos : (gramDet B (j.val + 1) : ℝ) ≠ 0 :=
        (Int.cast_pos.mpr (gramDet_pos B hdet (by omega))).ne'
      field_simp
    have hr := roundDiv_real_abs_sub hd_pos (a := bareissFinal B m j)
    rw [hmu_eq] at hr
    have hmj := hmu_m j le_rfl
    have habsR : |(roundDiv (bareissFinal B m j) (bareissFinal B j j) : ℝ)| < (((2 : Int) ^ 145 : Int) : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub (roundDiv (bareissFinal B m j) (bareissFinal B j j) : ℝ) (mu B m j)
      rw [abs_sub_comm] at hr
      have hle : |(roundDiv (bareissFinal B m j) (bareissFinal B j j) : ℝ)| ≤ |mu B m j| + 1 / 2 := by
        linarith
      exact lt_of_le_of_lt hle (real_add_half_lt_ipow hmj (by decide))
    exact abs_int_lt_pow_of_real habsR
  have ha_lt := hml_lt j le_rfl
  have h2d_lt : |2 * bareissFinal B j j| < (2 : Int) ^ 274 := by
    rw [abs_of_pos (by omega), show (274 : Nat) = 273 + 1 by decide, pow_succ]
    omega
  have h2ad_lt : |2 * |bareissFinal B m j| + bareissFinal B j j| < (2 : Int) ^ 419 := by
    rw [abs_of_pos (by have := abs_nonneg (bareissFinal B m j); omega)]
    have hpow1 : (2 : Int) ^ 273 ≤ (2 : Int) ^ 417 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hpow2 : (2 : Int) ^ 419 = 4 * (2 : Int) ^ 417 := by
      rw [show (419 : Nat) = 2 + 417 by decide, pow_add]; norm_num
    omega
  have hd_abs : |bareissFinal B j j| < (2 : Int) ^ 273 := by rwa [abs_of_pos hd_pos]
  refine ⟨hd_pos,
    fits10_of_abs_lt_pow (by decide) hd_abs,
    fits10_of_abs_lt_pow (by decide) h2d_lt,
    fits10_of_abs_lt_pow (by decide) ha_lt,
    fits10_of_abs_lt_pow (by decide) h2ad_lt,
    fits10_of_abs_lt_pow (by decide) hq_lt, ?_⟩
  intro l hlj
  have hml := hml_lt l hlj
  have hjl := hjl_le l hlj
  have hprod : |roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l| < (2 : Int) ^ 418 := by
    rw [abs_mul, show (418 : Nat) = 145 + 273 by decide, pow_add]
    exact mul_lt_mul'' hq_lt hjl (abs_nonneg _) (abs_nonneg _)
  have hdiff : |bareissFinal B m l - roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l| < (2 : Int) ^ 419 := by
    have htri := abs_sub (bareissFinal B m l) (roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l)
    have hpow1 : (2 : Int) ^ 417 ≤ (2 : Int) ^ 418 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hpow2 : (2 : Int) ^ 419 = (2 : Int) ^ 418 + (2 : Int) ^ 418 := by
      rw [← mul_two, ← pow_succ]
    have hsum : |bareissFinal B m l| + |roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l| <
        (2 : Int) ^ 418 + (2 : Int) ^ 418 := add_lt_add (lt_of_lt_of_le hml hpow1) hprod
    exact lt_of_le_of_lt htri (hpow2 ▸ hsum)
  exact ⟨fits10_of_abs_lt_pow (by decide) hml,
         fits10_of_abs_lt_pow (by decide) hjl,
         fits10_of_abs_lt_pow (by decide) hprod,
         fits10_of_abs_lt_pow (by decide) hdiff⟩

end HermiteSVP.LLL.Math
