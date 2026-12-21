import Submission.Math.GramSchmidt

/-!
# Uniform Bit-Width and Per-Index Swap-Count Bounds for Native `dim-8` `(5/6)`-LLL

All intermediate integers in `compute_bareiss`, size reduction, Lovász checks, and `O(k)`
incremental swap updates stay strictly inside `[-2^575, 2^575 - 1]` (9 signed 64-bit limbs),
and all outer-loop basis entries stay strictly inside `[-2^21, 2^21]` (`< 2^63`, 1 signed 64-bit word).
-/

namespace HermiteSVP.LLL.Math

open scoped BigOperators

/-- Signed 9-limb (`576`-bit) integer range: `[-2^575, 2^575 - 1]`. -/
def Fits9 (x : Int) : Prop :=
  -(2 : Int) ^ 575 ≤ x ∧ x < (2 : Int) ^ 575

/-- Signed 1-limb (`64`-bit) integer range: `[-2^63, 2^63 - 1]`. -/
def Fits1 (x : Int) : Prop :=
  -(2 : Int) ^ 63 ≤ x ∧ x < (2 : Int) ^ 63

lemma fits9_of_abs_lt {x : Int} (h : |x| < (2 : Int) ^ 575) : Fits9 x :=
  ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2⟩

lemma fits1_of_abs_lt {x : Int} (h : |x| < (2 : Int) ^ 63) : Fits1 x :=
  ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2⟩

lemma fits9_of_abs_lt_pow {x : Int} {e : Nat} (he : e ≤ 575) (h : |x| < (2 : Int) ^ e) :
    Fits9 x := by
  have hp : (2 : Int) ^ e ≤ (2 : Int) ^ 575 := pow_le_pow_right₀ (by norm_num) he
  exact fits9_of_abs_lt (lt_of_lt_of_le h hp)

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
    has magnitude `< 2^551 < 2^575` (fits cleanly in 9 signed limbs!). -/
lemma bareiss_num_fits9 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {p : Nat} (hp : p + 1 < k) (i j : Fin k) :
    Fits9 (bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j) ∧
    Fits9 (bareissInt B p i ⟨p, by omega⟩ * bareissInt B p ⟨p, by omega⟩ j) ∧
    Fits9 (bareissInt B p ⟨p, by omega⟩ ⟨p, by omega⟩ * bareissInt B p i j -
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
  exact ⟨fits9_of_abs_lt_pow (by decide) hp1, fits9_of_abs_lt_pow (by decide) hp2,
         fits9_of_abs_lt_pow (by decide) hsub⟩

/-- All `(5/6)`-Lovász check intermediate values fit cleanly in 9 signed limbs (`< 2^550 < 2^575`),
    with tight `m`-dependent magnitude bound `dnext * dprev + lam * lam < 2^(78 * m + 1)`. -/
lemma lovasz_fits9 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m) :
    let dprev := gramDet B (m - 1)
    let dm := gramDet B m
    let dnext := gramDet B (m + 1)
    let lam := bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩
    Fits9 (dnext * dprev) ∧ Fits9 (lam * lam) ∧ Fits9 (dnext * dprev + lam * lam) ∧
    Fits9 (6 * (dnext * dprev + lam * lam)) ∧ Fits9 (dm * dm) ∧ Fits9 (5 * (dm * dm)) ∧
    |dnext * dprev + lam * lam| < (2 : Int) ^ (78 * m + 1) ∧
    dm < (2 : Int) ^ (39 * m) := by
  intro dprev dm dnext lam
  have hdprev0 : 0 < dprev := gramDet_pos B hdet (by omega)
  have hdm0 : 0 < dm := gramDet_pos B hdet (by omega)
  have hdnext0 : 0 < dnext := gramDet_pos B hdet (by omega)
  have hdprev : dprev ≤ (2 : Int) ^ (39 * (m - 1)) := gramDet_le_pow B hdet hgs (m - 1) (by omega)
  have hdm : dm < (2 : Int) ^ (39 * m) := gramDet_lt_pow_pos B hdet hgs m (by omega) (by omega)
  have hdnext : dnext < (2 : Int) ^ (39 * (m + 1)) := gramDet_lt_pow_pos B hdet hgs (m + 1) (by omega) (by omega)
  have hlam : |lam| < (2 : Int) ^ (39 * m) :=
    lt_of_le_of_lt (by linarith [abs_nonneg lam] : |lam| ≤ dm) hdm
  have h1m : |dnext * dprev| < (2 : Int) ^ (78 * m) := by
    rw [abs_of_pos (mul_pos hdnext0 hdprev0), show 78 * m = 39 * (m + 1) + 39 * (m - 1) by omega, pow_add]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hdnext hdprev0) (mul_le_mul_of_nonneg_left hdprev (by positivity))
  have h2m : |lam * lam| < (2 : Int) ^ (78 * m) := by
    rw [abs_mul, show 78 * m = 39 * m + 39 * m by omega, pow_add]
    exact mul_lt_mul'' hlam hlam (abs_nonneg _) (abs_nonneg _)
  have h3m : |dnext * dprev + lam * lam| < (2 : Int) ^ (78 * m + 1) := by
    calc |dnext * dprev + lam * lam|
        ≤ |dnext * dprev| + |lam * lam| := abs_add_le _ _
      _ < (2 : Int) ^ (78 * m) + (2 : Int) ^ (78 * m) := add_lt_add h1m h2m
      _ = (2 : Int) ^ (78 * m + 1) := by rw [← mul_two, ← pow_succ]
  have hm7 : m ≤ 7 := by omega
  have h1 : |dnext * dprev| < (2 : Int) ^ 546 :=
    lt_of_lt_of_le h1m (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : |lam * lam| < (2 : Int) ^ 546 :=
    lt_of_lt_of_le h2m (pow_le_pow_right₀ (by norm_num) (by omega))
  have h3 : |dnext * dprev + lam * lam| < (2 : Int) ^ 547 :=
    lt_of_lt_of_le h3m (pow_le_pow_right₀ (by norm_num) (by omega))
  have h4 : |6 * (dnext * dprev + lam * lam)| < (2 : Int) ^ 550 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 6)]
    calc 6 * |dnext * dprev + lam * lam|
        < 6 * (2 : Int) ^ 547 := mul_lt_mul_of_pos_left h3 (by norm_num)
      _ ≤ 8 * (2 : Int) ^ 547 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : Int) ^ 550 := by rw [show (550 : Nat) = 3 + 547 by decide, pow_add, show (2 : Int) ^ 3 = 8 by norm_num]
  have h5 : |dm * dm| < (2 : Int) ^ 546 := by
    rw [abs_of_pos (mul_pos hdm0 hdm0), show (546 : Nat) = 273 + 273 by decide, pow_add]
    have hdm' : dm < (2 : Int) ^ 273 := lt_of_lt_of_le hdm (pow_le_pow_right₀ (by norm_num) (by omega))
    exact mul_lt_mul'' hdm' hdm' hdm0.le hdm0.le
  have h6 : |5 * (dm * dm)| < (2 : Int) ^ 549 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 5)]
    calc 5 * |dm * dm|
        < 5 * (2 : Int) ^ 546 := mul_lt_mul_of_pos_left h5 (by norm_num)
      _ ≤ 8 * (2 : Int) ^ 546 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : Int) ^ 549 := by rw [show (549 : Nat) = 3 + 546 by decide, pow_add, show (2 : Int) ^ 3 = 8 by norm_num]
  exact ⟨fits9_of_abs_lt_pow (by decide) h1, fits9_of_abs_lt_pow (by decide) h2,
         fits9_of_abs_lt_pow (by decide) h3, fits9_of_abs_lt_pow (by decide) h4,
         fits9_of_abs_lt_pow (by decide) h5, fits9_of_abs_lt_pow (by decide) h6,
         h3m, hdm⟩

/-- All `O(k)` incremental swap-update intermediates for `i > m` fit cleanly in 9 signed limbs
    with tight `m`-dependent magnitude `< 2^(78 * m + 42) ≤ 2^510 < 2^575`! -/
lemma swap_update_fits9 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (hcol : ∀ l : Fin k, normSq (col B l) < (2 : ℝ) ^ 41)
    {m : Nat} (hm1 : 1 ≤ m) (hmk : m < k)
    (hsr : 2 * |bareissFinal B ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ gramDet B m)
    {i : Fin k} (hi : m < i.val) :
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    let dprev := gramDet B (m - 1)
    let dm := gramDet B (m + 1)
    let lam := bareissFinal B m2 m1
    let a := bareissFinal B i m1
    let b := bareissFinal B i m2
    Fits9 (dprev * b) ∧ Fits9 (lam * a) ∧ Fits9 (dprev * b + lam * a) ∧
    Fits9 (dm * a) ∧ Fits9 (lam * b) ∧ Fits9 (dm * a - lam * b) ∧
    |dprev * b + lam * a| < (2 : Int) ^ (78 * m + 42) ∧
    |dm * a - lam * b| < (2 : Int) ^ (78 * m + 42) := by
  intro m1 m2 dprev dm lam a b
  have hm6 : m ≤ 6 := by omega
  have hdprev0 : 0 < dprev := gramDet_pos B hdet (by omega)
  have hdm10 : 0 < gramDet B m := gramDet_pos B hdet (by omega)
  have hdm0 : 0 < dm := gramDet_pos B hdet (by omega)
  have hdprev : dprev ≤ (2 : Int) ^ (39 * (m - 1)) := gramDet_le_pow B hdet hgs (m - 1) (by omega)
  have hdm1 : gramDet B m < (2 : Int) ^ (39 * m) := gramDet_lt_pow_pos B hdet hgs m (by omega) (by omega)
  have hdm : dm < (2 : Int) ^ (39 * (m + 1)) := gramDet_lt_pow_pos B hdet hgs (m + 1) (by omega) (by omega)
  have hlam : |lam| < (2 : Int) ^ (39 * m) :=
    lt_of_le_of_lt (by linarith [abs_nonneg lam] : |lam| ≤ gramDet B m) hdm1
  have ha : |a| < (2 : Int) ^ (39 * (m - 1) + 41) := by
    dsimp only [a]; rw [bareissFinal_lower B (by dsimp [m1]; omega)]
    exact bareissInt_abs_lt B hdet hgs hcol (by omega) i m1
  have hb : |b| < (2 : Int) ^ (39 * m + 41) := by
    dsimp only [b]; rw [bareissFinal_lower B (by dsimp [m2]; omega)]
    exact bareissInt_abs_lt B hdet hgs hcol (by omega) i m2
  have hp1 : |dprev * b| < (2 : Int) ^ (78 * m + 41) := by
    rw [abs_mul, abs_of_pos hdprev0]
    have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hb hdprev0) (mul_le_mul_of_nonneg_right hdprev (by positivity))
    rw [← pow_add] at h1
    exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp2 : |lam * a| < (2 : Int) ^ (78 * m + 41) := by
    rw [abs_mul]
    have h1 := mul_lt_mul'' hlam ha (abs_nonneg _) (abs_nonneg _)
    rw [← pow_add] at h1
    exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsum : |dprev * b + lam * a| < (2 : Int) ^ (78 * m + 42) := by
    calc |dprev * b + lam * a|
        ≤ |dprev * b| + |lam * a| := abs_add_le _ _
      _ < (2 : Int) ^ (78 * m + 41) + (2 : Int) ^ (78 * m + 41) := add_lt_add hp1 hp2
      _ = (2 : Int) ^ (78 * m + 42) := by rw [← mul_two, ← pow_succ]
  have hp3 : |dm * a| < (2 : Int) ^ (78 * m + 41) := by
    rw [abs_mul, abs_of_pos hdm0]
    have h1 := mul_lt_mul'' hdm ha hdm0.le (abs_nonneg _)
    rw [← pow_add] at h1
    exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hp4 : |lam * b| < (2 : Int) ^ (78 * m + 41) := by
    rw [abs_mul]
    have h1 := mul_lt_mul'' hlam hb (abs_nonneg _) (abs_nonneg _)
    rw [← pow_add] at h1
    exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdiff : |dm * a - lam * b| < (2 : Int) ^ (78 * m + 42) := by
    calc |dm * a - lam * b|
        ≤ |dm * a| + |lam * b| := abs_sub _ _
      _ < (2 : Int) ^ (78 * m + 41) + (2 : Int) ^ (78 * m + 41) := add_lt_add hp3 hp4
      _ = (2 : Int) ^ (78 * m + 42) := by rw [← mul_two, ← pow_succ]
  exact ⟨fits9_of_abs_lt_pow (by omega) hp1, fits9_of_abs_lt_pow (by omega) hp2,
         fits9_of_abs_lt_pow (by omega) hsum, fits9_of_abs_lt_pow (by omega) hp3,
         fits9_of_abs_lt_pow (by omega) hp4, fits9_of_abs_lt_pow (by omega) hdiff,
         hsum, hdiff⟩

/-- Per-index swap bound for `δ = 5/6`:
    `2^39 * 5^149 < 6^149`, so at index `m ∈ {1..7}`, at most `149 * m` swaps can ever occur! -/
def maxSwapsFor (m : Nat) : Nat := 149 * m

lemma swap_bound_base_5_6 : (2 : Int) ^ 39 * (5 : Int) ^ 149 < (6 : Int) ^ 149 := by
  norm_num

lemma swap_bound_pow_for {m : Nat} (hm : 1 ≤ m) :
    (2 : Int) ^ (39 * m) * (5 : Int) ^ (maxSwapsFor m) < (6 : Int) ^ (maxSwapsFor m) := by
  have hpow : ((2 : Int) ^ 39 * (5 : Int) ^ 149) ^ m < ((6 : Int) ^ 149) ^ m :=
    pow_lt_pow_left₀ swap_bound_base_5_6 (by positivity) (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
  simpa [maxSwapsFor] using hpow

/-- If `s` swaps have occurred at index `m` (each shrinking `gramDet B m` by `< 5 / 6` from `< 2^(39*m)`),
    then `s < maxSwapsFor m = 149 * m`! -/
lemma swaps_lt_maxFor {m s : Nat} (hm : 1 ≤ m) {D0 Ds : Int} (hD0 : D0 < (2 : Int) ^ (39 * m))
    (hDs : 1 ≤ Ds) (hshrink : (6 : Int) ^ s * Ds ≤ (5 : Int) ^ s * D0) : s < maxSwapsFor m := by
  by_contra hge
  push Not at hge
  have hpow : (2 : Int) ^ (39 * m) * (5 : Int) ^ s < (6 : Int) ^ s := by
    have hbase := swap_bound_pow_for hm
    have hdiff : (5 : Int) ^ (s - maxSwapsFor m) ≤ (6 : Int) ^ (s - maxSwapsFor m) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h1 : (2 : Int) ^ (39 * m) * (5 : Int) ^ maxSwapsFor m * (5 : Int) ^ (s - maxSwapsFor m) <
        (6 : Int) ^ maxSwapsFor m * (5 : Int) ^ (s - maxSwapsFor m) :=
      mul_lt_mul_of_pos_right hbase (by positivity)
    have h2 : (6 : Int) ^ maxSwapsFor m * (5 : Int) ^ (s - maxSwapsFor m) ≤
        (6 : Int) ^ maxSwapsFor m * (6 : Int) ^ (s - maxSwapsFor m) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hmul : (2 : Int) ^ (39 * m) * (5 : Int) ^ maxSwapsFor m * (5 : Int) ^ (s - maxSwapsFor m) <
        (6 : Int) ^ maxSwapsFor m * (6 : Int) ^ (s - maxSwapsFor m) := lt_of_lt_of_le h1 h2
    rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_of_le hge] at hmul
    exact hmul
  have h1 : (6 : Int) ^ s ≤ (6 : Int) ^ s * Ds := le_mul_of_one_le_right (by positivity) hDs
  have h2 : (5 : Int) ^ s * D0 < (5 : Int) ^ s * (2 : Int) ^ (39 * m) :=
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

/-- Per-index lower bound on `‖b*_l‖²`: `1 ≤ 2^(39 * l.val) * ‖b*_l‖²`. -/
lemma one_le_pow_mul_gs_normSq {k : Nat} (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    (l : Fin k) :
    (1 : ℝ) ≤ (((2 : Int) ^ (39 * l.val) : Int) : ℝ) * normSq (gs B l) := by
  have hgs_eq := gramDet_succ_real B hdet l.isLt
  have hdl1 : (1 : ℝ) ≤ (gramDet B (l.val + 1) : ℝ) := by
    have : (1 : Int) ≤ gramDet B (l.val + 1) := gramDet_pos B hdet (by omega)
    exact_mod_cast this
  have hdl_le : (gramDet B l.val : ℝ) ≤ (((2 : Int) ^ (39 * l.val) : Int) : ℝ) := by
    exact_mod_cast gramDet_le_pow B hdet hgs l.val (by omega)
  have hmul : (1 : ℝ) ≤ (gramDet B l.val : ℝ) * normSq (gs B l) := by
    have : (⟨l.val, l.isLt⟩ : Fin k) = l := Fin.eta l l.isLt
    rw [this] at hgs_eq
    exact hgs_eq ▸ hdl1
  exact le_trans hmul (mul_le_mul_of_nonneg_right hdl_le (gs_normSq_pos B hdet l).le)

/-- Initial per-index bound `|mu B m l| < 2^(21 + 20 * l.val)` before size reduction of column `m`. -/
lemma mu_abs_lt_initial {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m l : Fin k} (hlm : l.val < m.val) (hbm : normSq (col B m) < (2 : ℝ) ^ 41) :
    |mu B m l| < (((2 : Int) ^ (21 + 20 * l.val) : Int) : ℝ) := by
  have hpos := gs_normSq_pos B hdet l
  have hcs := cauchy_schwarz_sq (col B m) (gs B l)
  have hinv := one_le_pow_mul_gs_normSq B hdet hgs l
  have hbm' : normSq (col B m) < (((2 : Int) ^ 41 : Int) : ℝ) := by
    rw [Int.cast_pow, Int.cast_ofNat]; exact hbm
  have h1 : (mu B m l) ^ 2 ≤ normSq (col B m) / normSq (gs B l) := by
    unfold mu
    rw [div_pow, div_le_div_iff₀ (pow_pos hpos 2) hpos]
    have : normSq (col B m) * normSq (gs B l) ^ 2 = (normSq (col B m) * normSq (gs B l)) * normSq (gs B l) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hcs hpos.le
  have h2 : normSq (col B m) / normSq (gs B l) <
      (((2 : Int) ^ 41 : Int) : ℝ) * (((2 : Int) ^ (39 * l.val) : Int) : ℝ) := by
    rw [div_lt_iff₀ hpos, mul_assoc]
    have h4 : normSq (col B m) < (((2 : Int) ^ 41 : Int) : ℝ) * 1 := by rw [mul_one]; exact hbm'
    have h41pos : (0 : ℝ) < (((2 : Int) ^ 41 : Int) : ℝ) :=
      Int.cast_pos.mpr (pow_pos (by norm_num) 41)
    have h5 : (((2 : Int) ^ 41 : Int) : ℝ) * 1 ≤
        (((2 : Int) ^ 41 : Int) : ℝ) * ((((2 : Int) ^ (39 * l.val) : Int) : ℝ) * normSq (gs B l)) :=
      mul_le_mul_of_nonneg_left hinv h41pos.le
    exact lt_of_lt_of_le h4 h5
  exact real_sq_lt_ipow2 h1 h2 (by omega)

/-- Initial uniform exponent for column `m`: for all `l < m`, `|mu B m l| < 2^(21 + 20 * (m - 1))`. -/
lemma mu_abs_lt_initial_m {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m l : Fin k} (hlm : l.val < m.val) (hbm : normSq (col B m) < (2 : ℝ) ^ 41) :
    |mu B m l| < (((2 : Int) ^ (21 + 20 * (m.val - 1)) : Int) : ℝ) := by
  have h1 := mu_abs_lt_initial hk8 B hdet hgs hlm hbm
  have hle : (2 : Int) ^ (21 + 20 * l.val) ≤ (2 : Int) ^ (21 + 20 * (m.val - 1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact lt_of_lt_of_le h1 (by exact_mod_cast hle)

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

/-- All 9-limb values appearing in one iteration of `sr_loop` fit strictly inside `Fits9`
    (`< 2^422 < 2^575`), with tight `(E, j)` magnitude bounds for `2 * |a| + d` and `2 * d`! -/
lemma sr_fits9 {k : Nat} (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (hgs : ∀ l : Fin k, normSq (gs B l) < (2 : ℝ) ^ 39)
    {m j : Fin k} (hjm : j.val < m.val) {E : Nat} (hE : E ≤ 147)
    (hmu_m : ∀ l : Fin k, l.val ≤ j.val → |mu B m l| < (((2 : Int) ^ E : Int) : ℝ))
    (hred_j : ∀ l : Fin k, l.val < j.val → |mu B j l| ≤ 1 / 2) :
    let d := bareissFinal B j j
    let a := bareissFinal B m j
    let q := roundDiv a d
    0 < d ∧
    Fits9 d ∧ Fits9 (2 * d) ∧
    Fits9 a ∧ Fits9 (2 * |a| + d) ∧
    Fits9 q ∧
    2 * d < (2 : Int) ^ (39 * (j.val + 1) + 1) ∧
    2 * |a| + d < (2 : Int) ^ (39 * (j.val + 1) + E + 2) ∧
    (∀ l : Fin k, l.val ≤ j.val →
      Fits9 (bareissFinal B m l) ∧
      Fits9 (bareissFinal B j l) ∧
      Fits9 (q * bareissFinal B j l) ∧
      Fits9 (bareissFinal B m l - q * bareissFinal B j l)) := by
  dsimp only
  have hj6 : j.val ≤ 6 := by omega
  have hd_eq : bareissFinal B j j = gramDet B (j.val + 1) := bareissFinal_diag B j
  have hd_pos : 0 < bareissFinal B j j := by rw [hd_eq]; exact gramDet_pos B hdet (by omega)
  have hd_lt_j : bareissFinal B j j < (2 : Int) ^ (39 * (j.val + 1)) := by
    rw [hd_eq]; exact gramDet_lt_pow_pos B hdet hgs (j.val + 1) (by omega) (by omega)
  have hd_lt : bareissFinal B j j < (2 : Int) ^ 273 :=
    lt_of_lt_of_le hd_lt_j (pow_le_pow_right₀ (by norm_num) (by omega))
  have hml_lt_j : ∀ l : Fin k, l.val ≤ j.val → |bareissFinal B m l| < (2 : Int) ^ (39 * (l.val + 1) + E) := by
    intro l hlj
    have hlm : l.val ≤ m.val := Nat.le_trans hlj (Nat.le_of_lt hjm)
    have hreal : (bareissFinal B m l : ℝ) = (gramDet B (l.val + 1) : ℝ) * mu B m l := by
      rw [bareissFinal_lower B hlm, bareissInt_mu B hdet m l]
    have hdl_pos : (0 : ℝ) < (gramDet B (l.val + 1) : ℝ) :=
      Int.cast_pos.mpr (gramDet_pos B hdet (by omega))
    have hdl_lt : (gramDet B (l.val + 1) : ℝ) < (((2 : Int) ^ (39 * (l.val + 1)) : Int) : ℝ) :=
      int_lt_ipow_real (gramDet_lt_pow_pos B hdet hgs (l.val + 1) (by omega) (by omega)) le_rfl
    have habsR : |(bareissFinal B m l : ℝ)| < (((2 : Int) ^ (39 * (l.val + 1) + E) : Int) : ℝ) := by
      rw [hreal, abs_mul, abs_of_pos hdl_pos]
      exact real_mul_lt_ipow hdl_pos.le (abs_nonneg _) hdl_lt (hmu_m l hlj) rfl
    exact abs_int_lt_pow_of_real habsR
  have hml_lt : ∀ l : Fin k, l.val ≤ j.val → |bareissFinal B m l| < (2 : Int) ^ 420 := fun l hlj =>
    lt_of_lt_of_le (hml_lt_j l hlj) (pow_le_pow_right₀ (by norm_num) (by omega))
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
  have hq_lt : |roundDiv (bareissFinal B m j) (bareissFinal B j j)| < (2 : Int) ^ 148 := by
    have hmu_eq : (bareissFinal B m j : ℝ) / (bareissFinal B j j : ℝ) = mu B m j := by
      rw [bareissFinal_lower B (Nat.le_of_lt hjm), bareissInt_mu B hdet m j, hd_eq]
      have hpos : (gramDet B (j.val + 1) : ℝ) ≠ 0 :=
        (Int.cast_pos.mpr (gramDet_pos B hdet (by omega))).ne'
      field_simp
    have hr := roundDiv_real_abs_sub hd_pos (a := bareissFinal B m j)
    rw [hmu_eq] at hr
    have hmj : |mu B m j| < (((2 : Int) ^ 147 : Int) : ℝ) :=
      lt_of_lt_of_le (hmu_m j le_rfl) (by exact_mod_cast pow_le_pow_right₀ (by norm_num : (1 : Int) ≤ 2) hE)
    have habsR : |(roundDiv (bareissFinal B m j) (bareissFinal B j j) : ℝ)| < (((2 : Int) ^ 148 : Int) : ℝ) := by
      have htri := abs_sub_abs_le_abs_sub (roundDiv (bareissFinal B m j) (bareissFinal B j j) : ℝ) (mu B m j)
      rw [abs_sub_comm] at hr
      have hle : |(roundDiv (bareissFinal B m j) (bareissFinal B j j) : ℝ)| ≤ |mu B m j| + 1 / 2 := by
        linarith
      exact lt_of_le_of_lt hle (real_add_half_lt_ipow hmj (by decide))
    exact abs_int_lt_pow_of_real habsR
  have ha_lt_j := hml_lt_j j le_rfl
  have ha_lt := hml_lt j le_rfl
  have h2d_lt_j : 2 * bareissFinal B j j < (2 : Int) ^ (39 * (j.val + 1) + 1) := by
    rw [pow_succ]; linarith
  have h2d_lt : |2 * bareissFinal B j j| < (2 : Int) ^ 274 := by
    rw [abs_of_pos (by linarith), show (274 : Nat) = 273 + 1 by decide, pow_succ]
    linarith
  have h2ad_lt_j : 2 * |bareissFinal B m j| + bareissFinal B j j < (2 : Int) ^ (39 * (j.val + 1) + E + 2) := by
    have hpow1 : (2 : Int) ^ (39 * (j.val + 1)) ≤ (2 : Int) ^ (39 * (j.val + 1) + E) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (2 : Int) ^ (39 * (j.val + 1) + E + 2) = 4 * (2 : Int) ^ (39 * (j.val + 1) + E) := by
      rw [pow_succ, pow_succ]; ring
    linarith
  have h2ad_lt : |2 * |bareissFinal B m j| + bareissFinal B j j| < (2 : Int) ^ 422 := by
    rw [abs_of_pos (by have := abs_nonneg (bareissFinal B m j); linarith)]
    have hle422 : 39 * (j.val + 1) + E + 2 ≤ 422 := by clear * - hj6 hE; omega
    have hpow422 : (2 : Int) ^ (39 * (j.val + 1) + E + 2) ≤ (2 : Int) ^ 422 :=
      pow_le_pow_right₀ (by norm_num : (1 : Int) ≤ 2) hle422
    exact lt_of_lt_of_le h2ad_lt_j hpow422
  have hd_abs : |bareissFinal B j j| < (2 : Int) ^ 273 := by rw [abs_of_pos hd_pos]; exact hd_lt
  refine ⟨hd_pos,
    fits9_of_abs_lt_pow (by decide) hd_abs,
    fits9_of_abs_lt_pow (by decide) h2d_lt,
    fits9_of_abs_lt_pow (by decide) ha_lt,
    fits9_of_abs_lt_pow (by decide) h2ad_lt,
    fits9_of_abs_lt_pow (by decide) hq_lt,
    h2d_lt_j, h2ad_lt_j, ?_⟩
  intro l hlj
  have hml := hml_lt l hlj
  have hjl := hjl_le l hlj
  have hprod : |roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l| < (2 : Int) ^ 421 := by
    rw [abs_mul, show (421 : Nat) = 148 + 273 by decide, pow_add]
    exact mul_lt_mul'' hq_lt hjl (abs_nonneg _) (abs_nonneg _)
  have hdiff : |bareissFinal B m l - roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l| < (2 : Int) ^ 422 := by
    have htri := abs_sub (bareissFinal B m l) (roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l)
    have hpow1 : (2 : Int) ^ 420 ≤ (2 : Int) ^ 421 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hpow2 : (2 : Int) ^ 422 = (2 : Int) ^ 421 + (2 : Int) ^ 421 := by
      rw [← mul_two, ← pow_succ]
    have hsum : |bareissFinal B m l| + |roundDiv (bareissFinal B m j) (bareissFinal B j j) * bareissFinal B j l| <
        (2 : Int) ^ 421 + (2 : Int) ^ 421 := add_lt_add (lt_of_lt_of_le hml hpow1) hprod
    exact lt_of_le_of_lt htri (hpow2 ▸ hsum)
  exact ⟨fits9_of_abs_lt_pow (by decide) hml,
         fits9_of_abs_lt_pow (by decide) hjl,
         fits9_of_abs_lt_pow (by decide) hprod,
         fits9_of_abs_lt_pow (by decide) hdiff⟩

end HermiteSVP.LLL.Math
