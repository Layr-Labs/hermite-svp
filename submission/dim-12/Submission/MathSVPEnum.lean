import Submission.MathCohnElkiesDim12

namespace HermiteSVP.LLL12

open Matrix

-- ============================================================================
-- 1. Fixed-Radius Centered Box Enumeration Parameters & Rounding Helpers
-- ============================================================================

def R_val (i : Nat) : Nat :=
  [1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 3][i]?.getD 0

def rdivInt (a b : Int) : Int :=
  (2 * a + b) / (2 * b)

def svpCenterSum {k : Nat} (st : LLLState k) (lvl : Fin k) (c : Nat → Int) : Int :=
  ∑ l : Fin k, if lvl < l then c l.val * st.lam l lvl else 0

def svpCenter {k : Nat} (st : LLLState k) (lvl : Fin k) (c : Nat → Int) : Int :=
  rdivInt (-svpCenterSum st lvl c) (st.d (lvl.val + 1))

def svpLo {k : Nat} (st : LLLState k) (lvl : Fin k) (c : Nat → Int) : Int :=
  if lvl.val + 1 = k then 0 else svpCenter st lvl c - (R_val lvl.val : Int)

def svpHi {k : Nat} (st : LLLState k) (lvl : Fin k) (c : Nat → Int) : Int :=
  if lvl.val + 1 = k then (R_val lvl.val : Int) else svpCenter st lvl c + (R_val lvl.val : Int)

def InBoxAbove {k : Nat} (st : LLLState k) (lvl : Nat) (c : Nat → Int) : Prop :=
  ∀ j : Fin k, lvl ≤ j.val → svpLo st j c ≤ c j.val ∧ c j.val ≤ svpHi st j c

def InBox {k : Nat} (st : LLLState k) (c : Nat → Int) : Prop :=
  InBoxAbove st 0 c

def linComb {k : Nat} (st : LLLState k) (c : Nat → Int) : Fin k → Int :=
  fun t => ∑ i : Fin k, c i.val * st.B i t

theorem R_val_le5 (i : Nat) : R_val i ≤ 5 := by
  rcases Nat.lt_or_ge i 12 with hi | hi
  · interval_cases i <;> decide
  · unfold R_val
    have : ([1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 3] : List Nat)[i]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [this]; decide

theorem R_val_spec (i : Nat) (hi : i < 11) :
    4 * (60 / 43 : ℚ) ^ i < ((2 * R_val i + 1 : Nat) : ℚ) ^ 2 := by
  interval_cases i <;> norm_num [R_val]

theorem rdivInt_dist_le_half (a b : Int) (hb : 0 < b) :
    |((rdivInt a b : Int) : ℚ) - (a : ℚ) / (b : ℚ)| ≤ 1 / 2 := by
  unfold rdivInt
  set q := (2 * a + b) / (2 * b)
  set r := (2 * a + b) % (2 * b)
  have hdiv : 2 * b * q + r = 2 * a + b := by
    have h := Int.emod_def (2 * a + b) (2 * b); dsimp only [q, r]; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrlt : r < 2 * b := Int.emod_lt_of_pos _ (by omega)
  have h1 : -b < 2 * b * q - 2 * a := by omega
  have h2 : 2 * b * q - 2 * a ≤ b := by omega
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have h1Q : -(b : ℚ) < 2 * (b : ℚ) * (q : ℚ) - 2 * (a : ℚ) := by exact_mod_cast h1
  have h2Q : 2 * (b : ℚ) * (q : ℚ) - 2 * (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · have : (q : ℚ) - (a : ℚ) / (b : ℚ) = (2 * (b : ℚ) * (q : ℚ) - 2 * (a : ℚ)) / (2 * (b : ℚ)) := by
      field_simp [ne_of_gt hbQ]
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  · have : (q : ℚ) - (a : ℚ) / (b : ℚ) = (2 * (b : ℚ) * (q : ℚ) - 2 * (a : ℚ)) / (2 * (b : ℚ)) := by
      field_simp [ne_of_gt hbQ]
    rw [this, div_le_iff₀ (by positivity)]
    linarith

theorem abs_rdivInt_le (a b M : Int) (hb : 0 < b) (_hM : 0 ≤ M) (ha : |a| ≤ M * b) :
    |rdivInt a b| ≤ M + 1 := by
  have hdist := rdivInt_dist_le_half a b hb
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have haQ : |(a : ℚ)| ≤ (M : ℚ) * (b : ℚ) := by exact_mod_cast ha
  have hdivQ : |(a : ℚ) / (b : ℚ)| ≤ (M : ℚ) := by
    rw [abs_div, abs_of_pos hbQ, div_le_iff₀ hbQ]; exact haQ
  have hqQ : |(rdivInt a b : ℚ)| ≤ (M : ℚ) + 1 / 2 := by
    have htri := abs_sub_abs_le_abs_sub (rdivInt a b : ℚ) ((a : ℚ) / (b : ℚ))
    linarith
  have hq1 : |(rdivInt a b : ℚ)| ≤ ((M + 1 : Int) : ℚ) := by push_cast; linarith
  exact_mod_cast hq1

theorem svpCenterSum_congr {k : Nat} (st : LLLState k) (lvl : Fin k) {c1 c2 : Nat → Int}
    (h : ∀ l : Fin k, lvl < l → c1 l.val = c2 l.val) :
    svpCenterSum st lvl c1 = svpCenterSum st lvl c2 := by
  unfold svpCenterSum
  apply Finset.sum_congr rfl; intro l _
  split_ifs with hl
  · rw [h l hl]
  · rfl

theorem svpCenter_congr {k : Nat} (st : LLLState k) (lvl : Fin k) {c1 c2 : Nat → Int}
    (h : ∀ l : Fin k, lvl < l → c1 l.val = c2 l.val) :
    svpCenter st lvl c1 = svpCenter st lvl c2 := by
  unfold svpCenter; rw [svpCenterSum_congr st lvl h]

theorem svpLo_congr {k : Nat} (st : LLLState k) (lvl : Fin k) {c1 c2 : Nat → Int}
    (h : ∀ l : Fin k, lvl < l → c1 l.val = c2 l.val) :
    svpLo st lvl c1 = svpLo st lvl c2 := by
  unfold svpLo; rw [svpCenter_congr st lvl h]

theorem svpHi_congr {k : Nat} (st : LLLState k) (lvl : Fin k) {c1 c2 : Nat → Int}
    (h : ∀ l : Fin k, lvl < l → c1 l.val = c2 l.val) :
    svpHi st lvl c1 = svpHi st lvl c2 := by
  unfold svpHi; rw [svpCenter_congr st lvl h]

theorem svpLo_le_svpHi {k : Nat} (st : LLLState k) (lvl : Fin k) (c : Nat → Int) :
    svpLo st lvl c ≤ svpHi st lvl c := by
  unfold svpLo svpHi
  split_ifs <;> omega

-- ============================================================================
-- 2. Coefficient & Intermediate Overflow Bounds Inside the Box
-- ============================================================================

theorem inBoxAbove_c_bound {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {lvl : Nat} {c : Nat → Int} (hbox : InBoxAbove st lvl c) :
    ∀ j : Fin k, lvl ≤ j.val → |c j.val| ≤ 6 * (2 : Int) ^ (k - 1 - j.val) := by
  obtain ⟨bstar, mu, gs, hred, _, _, _⟩ := hinv.exists_gs
  -- Strong downward induction on `d = k - 1 - j.val`
  intro j hj
  have hmain : ∀ d : Nat, ∀ j' : Fin k, k - 1 - j'.val = d → lvl ≤ j'.val →
      |c j'.val| ≤ 6 * (2 : Int) ^ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j' hjd hj'
      have ⟨hlo, hhi⟩ := hbox j' hj'
      by_cases htop : j'.val + 1 = k
      · have hd0 : d = 0 := by omega
        subst hd0
        unfold svpLo at hlo; unfold svpHi at hhi
        rw [if_pos htop] at hlo hhi
        have hR : (R_val j'.val : Int) ≤ 5 := by exact_mod_cast R_val_le5 j'.val
        rw [abs_le]; omega
      · have hdj_pos : 0 < st.d (j'.val + 1) := gs.d_pos (j'.val + 1) (by omega)
        -- Sum of `|c l|` for `l > j'` is at most `6 * (2^d - 1)`
        have hsum_c : ∑ l : Fin k, (if j' < l then |c l.val| else 0) ≤ 6 * ((2 : Int) ^ d - 1) := by
          have hsub : ∑ l : Fin k, (if j' < l then |c l.val| else 0) ≤
              ∑ m ∈ Finset.range d, 6 * (2 : Int) ^ m := by
            have hreidx : ∑ l : Fin k, (if j' < l then |c l.val| else 0) =
                ∑ m ∈ Finset.range d, |c (k - 1 - m)| := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun l _ => k - 1 - l.val) ?_ ?_ ?_ ?_
              · intro l hl
                have hgt : j'.val < l.val := (Finset.mem_filter.mp hl).2
                have hlt := l.isLt
                exact Finset.mem_range.mpr (by omega)
              · intro l1 hl1 l2 hl2 heq
                have h1 := l1.isLt; have h2 := l2.isLt
                exact Fin.ext (by omega)
              · intro m hm
                have hmd : m < d := Finset.mem_range.mp hm
                refine ⟨⟨k - 1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j'.val < k - 1 - m; omega⟩, by dsimp only; omega⟩
              · intro l _; have := l.isLt; congr 2; omega
            rw [hreidx]
            apply Finset.sum_le_sum; intro m hm
            have hmd : m < d := Finset.mem_range.mp hm
            exact ih m hmd ⟨k - 1 - m, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hgeom : ∀ n : Nat, ∑ m ∈ Finset.range n, (2 : Int) ^ m = (2 : Int) ^ n - 1 := by
            intro n; induction n with
            | zero => simp
            | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; ring
          rw [← Finset.mul_sum, hgeom d] at hsub
          exact hsub
        -- Bound `|-svpCenterSum st j' c| ≤ (∑_{l > j'} |c l|) * d(j'+1)`
        have hsum_lam : |-svpCenterSum st j' c| ≤
            (∑ l : Fin k, if j' < l then |c l.val| else 0) * st.d (j'.val + 1) := by
          rw [abs_neg]
          unfold svpCenterSum
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          split_ifs with hl
          · rw [abs_mul]
            have hlam_le : |st.lam l j'| ≤ st.d (j'.val + 1) := by
              have h2 := hred l l.isLt j' hl
              omega
            exact mul_le_mul_of_nonneg_left hlam_le (abs_nonneg _)
          · simp
        have hM_nn : 0 ≤ ∑ l : Fin k, (if j' < l then |c l.val| else 0) :=
          Finset.sum_nonneg (fun l _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
        have hcen_abs : |svpCenter st j' c| ≤ (∑ l : Fin k, if j' < l then |c l.val| else 0) + 1 :=
          abs_rdivInt_le _ _ _ hdj_pos hM_nn hsum_lam
        unfold svpLo at hlo; unfold svpHi at hhi
        rw [if_neg htop] at hlo hhi
        have hR : (R_val j'.val : Int) ≤ 5 := by exact_mod_cast R_val_le5 j'.val
        have hc_abs : |c j'.val| ≤ (∑ l : Fin k, if j' < l then |c l.val| else 0) + 1 + (R_val j'.val : Int) := by
          rw [abs_le] at hcen_abs ⊢; omega
        linarith
  exact hmain (k - 1 - j.val) j rfl hj

theorem inBoxAbove_c_abs_le {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {lvl : Nat} {c : Nat → Int} (hbox : InBoxAbove st lvl c)
    (j : Fin k) (hj : lvl ≤ j.val) :
    |c j.val| ≤ 12288 := by
  have h1 := inBoxAbove_c_bound hk12 hinv hbox j hj
  have hpow : (2 : Int) ^ (k - 1 - j.val) ≤ (2 : Int) ^ 11 :=
    pow_le_pow_right₀ (by decide) (by omega)
  have h2048 : (2 : Int) ^ 11 = 2048 := by norm_num
  linarith

theorem svp_center_intermediate_bounds {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) (lvl : Fin k) (hlvl : lvl.val + 1 < k)
    {c : Nat → Int} (hbox : InBoxAbove st (lvl.val + 1) c) :
    (∀ l : Fin k, lvl < l → |c l.val * st.lam l lvl| ≤ (2 : Int) ^ 518) ∧
    (∀ m : Nat, |∑ l : Fin k, if lvl.val < l.val ∧ l.val < m then c l.val * st.lam l lvl else 0| ≤ (2 : Int) ^ 522) ∧
    |svpCenterSum st lvl c| ≤ (2 : Int) ^ 522 ∧
    st.d (lvl.val + 1) ≤ (2 : Int) ^ 504 ∧
    0 < st.d (lvl.val + 1) ∧
    |svpCenter st lvl c| ≤ 12288 ∧
    |svpLo st lvl c| ≤ 12293 ∧
    |svpHi st lvl c| ≤ 12293 := by
  obtain ⟨bstar, mu, gs, hred, _, _, _⟩ := hinv.exists_gs
  have hd_pos : 0 < st.d (lvl.val + 1) := gs.d_pos (lvl.val + 1) (by omega)
  have hd_le : st.d (lvl.val + 1) ≤ (2 : Int) ^ 504 := by
    have h1 := gs.d_bound (lvl.val + 1) (by omega)
    have h2 : M0_INT ^ (lvl.val + 1) ≤ M0_INT ^ 12 :=
      pow_le_pow_right₀ (by unfold M0_INT; norm_num) (by omega)
    have h3 : M0_INT ^ 12 = (2 : Int) ^ 504 := by unfold M0_INT; rw [← pow_mul]
    linarith
  have hterm : ∀ l : Fin k, lvl < l → |c l.val * st.lam l lvl| ≤ (2 : Int) ^ 518 := by
    intro l hl
    have hc := inBoxAbove_c_abs_le hk12 hinv hbox l (by change lvl.val < l.val at hl; omega)
    have hlam : |st.lam l lvl| ≤ st.d (lvl.val + 1) := by have := hred l l.isLt lvl hl; omega
    rw [abs_mul]
    calc |c l.val| * |st.lam l lvl|
        ≤ (2 : Int) ^ 14 * (2 : Int) ^ 504 := mul_le_mul (by linarith) (hlam.trans hd_le) (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 518 := by rw [← pow_add]
  have hpart : ∀ m : Nat, |∑ l : Fin k, if lvl.val < l.val ∧ l.val < m then c l.val * st.lam l lvl else 0| ≤ (2 : Int) ^ 522 := by
    intro m
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l : Fin k, |if lvl.val < l.val ∧ l.val < m then c l.val * st.lam l lvl else 0|
        ≤ ∑ _l : Fin k, (2 : Int) ^ 518 := Finset.sum_le_sum fun l _ => by
          split_ifs with h
          · exact hterm l h.1
          · simp
      _ = (k : Int) * (2 : Int) ^ 518 := by simp
      _ ≤ (16 : Int) * (2 : Int) ^ 518 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (2 : Int) ^ 522 := by rw [show (16 : Int) = 2 ^ 4 by norm_num, ← pow_add]
  have hfull : |svpCenterSum st lvl c| ≤ (2 : Int) ^ 522 := by
    have heq : svpCenterSum st lvl c = ∑ l : Fin k, if lvl.val < l.val ∧ l.val < k then c l.val * st.lam l lvl else 0 := by
      unfold svpCenterSum
      apply Finset.sum_congr rfl; intro l _
      have := l.isLt; split_ifs <;> [rfl; omega; omega; rfl]
    rw [heq]; exact hpart k
  -- Also bound `|svpCenter st lvl c| ≤ 12288` using `inBoxAbove_c_bound` on `l > lvl`
  have hcen_abs : |svpCenter st lvl c| ≤ 12288 := by
    have hsum_c : ∑ l : Fin k, (if lvl < l then |c l.val| else 0) ≤ 6 * ((2 : Int) ^ (k - 1 - lvl.val) - 1) := by
      have hreidx : ∑ l : Fin k, (if lvl < l then |c l.val| else 0) =
          ∑ m ∈ Finset.range (k - 1 - lvl.val), |c (k - 1 - m)| := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun l _ => k - 1 - l.val) ?_ ?_ ?_ ?_
        · intro l hl; have := (Finset.mem_filter.mp hl).2; have := l.isLt; exact Finset.mem_range.mpr (by omega)
        · intro l1 _ l2 _ heq; have := l1.isLt; have := l2.isLt; exact Fin.ext (by omega)
        · intro m hm; have hmd := Finset.mem_range.mp hm
          exact ⟨⟨k - 1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change lvl.val < k - 1 - m; omega⟩, by dsimp only; omega⟩
        · intro l _; have := l.isLt; congr 2; omega
      rw [hreidx]
      have hgeom : ∀ n : Nat, ∑ m ∈ Finset.range n, (2 : Int) ^ m = (2 : Int) ^ n - 1 := by
        intro n; induction n with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; ring
      calc ∑ m ∈ Finset.range (k - 1 - lvl.val), |c (k - 1 - m)|
          ≤ ∑ m ∈ Finset.range (k - 1 - lvl.val), 6 * (2 : Int) ^ m := by
            apply Finset.sum_le_sum; intro m hm; have hmd := Finset.mem_range.mp hm
            have h1 := inBoxAbove_c_bound hk12 hinv hbox ⟨k - 1 - m, by omega⟩ (by dsimp only; omega)
            simpa [show k - 1 - (k - 1 - m) = m by omega] using h1
        _ = 6 * ((2 : Int) ^ (k - 1 - lvl.val) - 1) := by rw [← Finset.mul_sum, hgeom]
    have hsum_lam : |-svpCenterSum st lvl c| ≤ (∑ l : Fin k, if lvl < l then |c l.val| else 0) * st.d (lvl.val + 1) := by
      rw [abs_neg]; unfold svpCenterSum; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      split_ifs with hl
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by have := hred l l.isLt lvl hl; omega) (abs_nonneg _)
      · simp
    have hM_nn : 0 ≤ ∑ l : Fin k, (if lvl < l then |c l.val| else 0) :=
      Finset.sum_nonneg (fun l _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
    have h1 := abs_rdivInt_le _ _ _ hd_pos hM_nn hsum_lam
    have hpow : (2 : Int) ^ (k - 1 - lvl.val) ≤ (2 : Int) ^ 11 := pow_le_pow_right₀ (by decide) (by omega)
    have h2048 : (2 : Int) ^ 11 = 2048 := by norm_num
    unfold svpCenter; linarith
  have hR : (R_val lvl.val : Int) ≤ 5 := by exact_mod_cast R_val_le5 lvl.val
  have hlo : |svpLo st lvl c| ≤ 12293 := by
    unfold svpLo; rw [if_neg (by omega)]; rw [abs_le] at hcen_abs ⊢; omega
  have hhi : |svpHi st lvl c| ≤ 12293 := by
    unfold svpHi; rw [if_neg (by omega)]; rw [abs_le] at hcen_abs ⊢; omega
  exact ⟨hterm, hpart, hfull, hd_le, hd_pos, hcen_abs, hlo, hhi⟩

theorem svp_leaf_intermediate_bounds {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {c : Nat → Int} (hbox : InBox st c) :
    (∀ i t : Fin k, |c i.val * st.B i t| ≤ (2 : Int) ^ 267) ∧
    (∀ t : Fin k, ∀ m : Nat, |∑ i : Fin k, if i.val < m then c i.val * st.B i t else 0| ≤ (2 : Int) ^ 271) ∧
    (∀ t : Fin k, |linComb st c t| ≤ (2 : Int) ^ 271) ∧
    (∀ t : Fin k, 0 ≤ (linComb st c t) * (linComb st c t) ∧ (linComb st c t) * (linComb st c t) ≤ (2 : Int) ^ 542) ∧
    (∀ m : Nat, 0 ≤ (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ∧
      (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ≤ (2 : Int) ^ 546) ∧
    (0 ≤ normSqZ (linComb st c) ∧ normSqZ (linComb st c) ≤ (2 : Int) ^ 546) := by
  obtain ⟨_, _, _, _, _, hnorm, _⟩ := hinv.exists_gs
  have hB : ∀ i t : Fin k, |st.B i t| ≤ (2 : Int) ^ 253 := by
    intro i t
    have hsq : (st.B i t) ^ 2 ≤ ((2 : Int) ^ 253) ^ 2 := by
      have h1 := (coord_sq_le_normSqZ (st.B i) t).trans (hnorm i (by omega))
      rw [sq, ← pow_mul]; exact h1
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hterm : ∀ i t : Fin k, |c i.val * st.B i t| ≤ (2 : Int) ^ 267 := by
    intro i t
    have hc := inBoxAbove_c_abs_le hk12 hinv hbox i (Nat.zero_le _)
    rw [abs_mul]
    calc |c i.val| * |st.B i t|
        ≤ (2 : Int) ^ 14 * (2 : Int) ^ 253 := mul_le_mul (by linarith) (hB i t) (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 267 := by rw [← pow_add]
  have hpart : ∀ t : Fin k, ∀ m : Nat, |∑ i : Fin k, if i.val < m then c i.val * st.B i t else 0| ≤ (2 : Int) ^ 271 := by
    intro t m
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin k, |if i.val < m then c i.val * st.B i t else 0|
        ≤ ∑ _i : Fin k, (2 : Int) ^ 267 := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact hterm i t
          · simp
      _ = (k : Int) * (2 : Int) ^ 267 := by simp
      _ ≤ (16 : Int) * (2 : Int) ^ 267 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (2 : Int) ^ 271 := by rw [show (16 : Int) = 2 ^ 4 by norm_num, ← pow_add]
  have hlc : ∀ t : Fin k, |linComb st c t| ≤ (2 : Int) ^ 271 := by
    intro t
    have heq : linComb st c t = ∑ i : Fin k, if i.val < k then c i.val * st.B i t else 0 := by
      unfold linComb; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    rw [heq]; exact hpart t k
  have hsq : ∀ t : Fin k, 0 ≤ linComb st c t * linComb st c t ∧ linComb st c t * linComb st c t ≤ (2 : Int) ^ 542 := by
    intro t
    refine ⟨mul_self_nonneg _, ?_⟩
    have h1 := hlc t
    have h2 : (linComb st c t) ^ 2 ≤ ((2 : Int) ^ 271) ^ 2 := by
      rw [← sq_abs (linComb st c t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq, ← pow_mul] at h2; exact h2
  have hnp : ∀ m : Nat, 0 ≤ (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ∧
      (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ≤ (2 : Int) ^ 546 := by
    intro m
    constructor
    · exact Finset.sum_nonneg fun t _ => by split_ifs <;> [exact (hsq t).1; exact le_rfl]
    · calc ∑ t : Fin k, (if t.val < m then linComb st c t * linComb st c t else 0)
          ≤ ∑ _t : Fin k, (2 : Int) ^ 542 := Finset.sum_le_sum fun t _ => by split_ifs <;> [exact (hsq t).2; positivity]
        _ = (k : Int) * (2 : Int) ^ 542 := by simp
        _ ≤ (16 : Int) * (2 : Int) ^ 542 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ = (2 : Int) ^ 546 := by rw [show (16 : Int) = 2 ^ 4 by norm_num, ← pow_add]
  have hnf : 0 ≤ normSqZ (linComb st c) ∧ normSqZ (linComb st c) ≤ (2 : Int) ^ 546 := by
    have heq : normSqZ (linComb st c) = ∑ t : Fin k, if t.val < k then linComb st c t * linComb st c t else 0 := by
      unfold normSqZ dotZ; apply Finset.sum_congr rfl; intro t _; simp [t.isLt]
    rw [heq]; exact hnp k
  exact ⟨hterm, hpart, hlc, hsq, hnp, hnf⟩

/-- Tight 64-bit register bounds for `svp_leaf` using `bstar_bound` (`|B[i][t]| ≤ 2^22`). -/
theorem svp_leaf_reg64_bounds {k : Nat} (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {c : Nat → Int} (hbox : InBox st c) :
    (∀ i t : Fin k, |st.B i t| ≤ (2 : Int) ^ 22) ∧
    (∀ i t : Fin k, |c i.val * st.B i t| ≤ (2 : Int) ^ 36) ∧
    (∀ t : Fin k, ∀ m : Nat, |∑ i : Fin k, if i.val < m then c i.val * st.B i t else 0| ≤ (2 : Int) ^ 40) ∧
    (∀ t : Fin k, |linComb st c t| ≤ (2 : Int) ^ 40) ∧
    (∀ t : Fin k, 0 ≤ linComb st c t * linComb st c t ∧ linComb st c t * linComb st c t ≤ (2 : Int) ^ 80) ∧
    (∀ m : Nat, 0 ≤ (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ∧
      (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ≤ (2 : Int) ^ 84) ∧
    (0 ≤ normSqZ (linComb st c) ∧ normSqZ (linComb st c) ≤ (2 : Int) ^ 84) := by
  obtain ⟨_, _, gs, hred, _, _, _⟩ := hinv.exists_gs
  have hB : ∀ i t : Fin k, |st.B i t| ≤ (2 : Int) ^ 22 := by
    intro i t
    have hnorm44 : normSqZ (st.B i) ≤ (2 : Int) ^ 44 :=
      gs.sizeReduced_norm_bound_44 hk12 i (fun j hj => hred i i.isLt j hj)
    have hsq : (st.B i t) ^ 2 ≤ ((2 : Int) ^ 22) ^ 2 := by
      have h1 := (coord_sq_le_normSqZ (st.B i) t).trans hnorm44
      rw [sq, ← pow_mul]; exact h1
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hterm : ∀ i t : Fin k, |c i.val * st.B i t| ≤ (2 : Int) ^ 36 := by
    intro i t
    have hc := inBoxAbove_c_abs_le hk12 hinv hbox i (Nat.zero_le _)
    rw [abs_mul]
    calc |c i.val| * |st.B i t|
        ≤ (2 : Int) ^ 14 * (2 : Int) ^ 22 := mul_le_mul (by linarith) (hB i t) (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 36 := by rw [← pow_add]
  have hpart : ∀ t : Fin k, ∀ m : Nat, |∑ i : Fin k, if i.val < m then c i.val * st.B i t else 0| ≤ (2 : Int) ^ 40 := by
    intro t m
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin k, |if i.val < m then c i.val * st.B i t else 0|
        ≤ ∑ _i : Fin k, (2 : Int) ^ 36 := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact hterm i t
          · simp
      _ = (k : Int) * (2 : Int) ^ 36 := by simp
      _ ≤ (16 : Int) * (2 : Int) ^ 36 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (2 : Int) ^ 40 := by rw [show (16 : Int) = 2 ^ 4 by norm_num, ← pow_add]
  have hlc : ∀ t : Fin k, |linComb st c t| ≤ (2 : Int) ^ 40 := by
    intro t
    have heq : linComb st c t = ∑ i : Fin k, if i.val < k then c i.val * st.B i t else 0 := by
      unfold linComb; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    rw [heq]; exact hpart t k
  have hsq : ∀ t : Fin k, 0 ≤ linComb st c t * linComb st c t ∧ linComb st c t * linComb st c t ≤ (2 : Int) ^ 80 := by
    intro t
    refine ⟨mul_self_nonneg _, ?_⟩
    have h2 : (linComb st c t) ^ 2 ≤ ((2 : Int) ^ 40) ^ 2 := by
      rw [← sq_abs (linComb st c t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlc t) 2
    rw [sq, ← pow_mul] at h2; exact h2
  have hnp : ∀ m : Nat, 0 ≤ (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ∧
      (∑ t : Fin k, if t.val < m then linComb st c t * linComb st c t else 0) ≤ (2 : Int) ^ 84 := by
    intro m
    constructor
    · exact Finset.sum_nonneg fun t _ => by split_ifs <;> [exact (hsq t).1; exact le_rfl]
    · calc ∑ t : Fin k, (if t.val < m then linComb st c t * linComb st c t else 0)
          ≤ ∑ _t : Fin k, (2 : Int) ^ 80 := Finset.sum_le_sum fun t _ => by split_ifs <;> [exact (hsq t).2; positivity]
        _ = (k : Int) * (2 : Int) ^ 80 := by simp
        _ ≤ (16 : Int) * (2 : Int) ^ 80 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ = (2 : Int) ^ 84 := by rw [show (16 : Int) = 2 ^ 4 by norm_num, ← pow_add]
  have hnf : 0 ≤ normSqZ (linComb st c) ∧ normSqZ (linComb st c) ≤ (2 : Int) ^ 84 := by
    have heq : normSqZ (linComb st c) = ∑ t : Fin k, if t.val < k then linComb st c t * linComb st c t else 0 := by
      unfold normSqZ dotZ; apply Finset.sum_congr rfl; intro t _; simp [t.isLt]
    rw [heq]; exact hnp k
  exact ⟨hB, hterm, hpart, hlc, hsq, hnp, hnf⟩

/-- Tight 64-bit register bounds for `svp_center` at `lvl = 0` (`d[1] ≤ 2^42`, `|lam[l][0]| ≤ 2^41`). -/
theorem svp_center0_reg64_bounds {k : Nat} (hk2 : 2 ≤ k) (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) {c : Nat → Int} (hbox : InBoxAbove st 1 c) :
    let f0 : Fin k := ⟨0, by omega⟩
    0 < st.d 1 ∧ st.d 1 ≤ (2 : Int) ^ 42 ∧
    (∀ l : Fin k, f0 < l → |st.lam l f0| ≤ (2 : Int) ^ 41) ∧
    (∀ l : Fin k, f0 < l → |c l.val * st.lam l f0| ≤ (2 : Int) ^ 55) ∧
    (∀ m : Nat, |∑ l : Fin k, if 0 < l.val ∧ l.val < m then c l.val * st.lam l f0 else 0| ≤ (2 : Int) ^ 59) ∧
    |svpCenterSum st f0 c| ≤ (2 : Int) ^ 59 := by
  dsimp only
  set f0 : Fin k := ⟨0, by omega⟩
  obtain ⟨_, _, gs, hred, _, _, _⟩ := hinv.exists_gs
  have hd1_pos : 0 < st.d 1 := gs.d_pos 1 (by omega)
  have hd1_le : st.d 1 ≤ (2 : Int) ^ 42 := by
    simpa [M0_INT] using gs.d_bound 1 (by omega)
  have hlam : ∀ l : Fin k, f0 < l → |st.lam l f0| ≤ (2 : Int) ^ 41 := by
    intro l hl
    have h2 : 2 * |st.lam l f0| ≤ st.d 1 := hred l l.isLt f0 hl
    omega
  have hterm : ∀ l : Fin k, f0 < l → |c l.val * st.lam l f0| ≤ (2 : Int) ^ 55 := by
    intro l hl
    have hc := inBoxAbove_c_abs_le hk12 hinv hbox l (by change 0 < l.val at hl; omega)
    rw [abs_mul]
    calc |c l.val| * |st.lam l f0|
        ≤ (2 : Int) ^ 14 * (2 : Int) ^ 41 := mul_le_mul (by linarith) (hlam l hl) (abs_nonneg _) (by positivity)
      _ = (2 : Int) ^ 55 := by rw [← pow_add]
  have hpart : ∀ m : Nat, |∑ l : Fin k, if 0 < l.val ∧ l.val < m then c l.val * st.lam l f0 else 0| ≤ (2 : Int) ^ 59 := by
    intro m
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l : Fin k, |if 0 < l.val ∧ l.val < m then c l.val * st.lam l f0 else 0|
        ≤ ∑ _l : Fin k, (2 : Int) ^ 55 := Finset.sum_le_sum fun l _ => by
          split_ifs with h
          · exact hterm l h.1
          · simp
      _ = (k : Int) * (2 : Int) ^ 55 := by simp
      _ ≤ (16 : Int) * (2 : Int) ^ 55 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (2 : Int) ^ 59 := by rw [show (16 : Int) = 2 ^ 4 by norm_num, ← pow_add]
  have hfull : |svpCenterSum st f0 c| ≤ (2 : Int) ^ 59 := by
    have heq : svpCenterSum st f0 c = ∑ l : Fin k, if 0 < l.val ∧ l.val < k then c l.val * st.lam l f0 else 0 := by
      unfold svpCenterSum
      apply Finset.sum_congr rfl; intro l _
      have := l.isLt; change (if (0 : Nat) < l.val then _ else _) = _
      split_ifs <;> [rfl; omega; omega; rfl]
    rw [heq]; exact hpart k
  exact ⟨hd1_pos, hd1_le, hlam, hterm, hpart, hfull⟩

-- ============================================================================
-- 3. Fixed-Radius Centered Box Completeness Theorem
-- ============================================================================

theorem linComb_inLattice {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (c : Nat → Int) :
    InLattice basis0 (linComb st c) := by
  obtain ⟨U, _, hUB⟩ := gs.unimod
  refine ⟨fun r => ∑ i : Fin k, U r i * c i.val, fun t => ?_⟩
  unfold linComb
  simp_rw [hUB, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro i _; ring

private theorem linComb_normSq_gs {k : Nat} {basis0 : Basis k} {st : LLLState k}
    {bstar mu} (gs : GSWitness basis0 st bstar mu) (c : Nat → Int) :
    (normSqZ (linComb st c) : ℚ) =
      ∑ j : Fin k, ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) ^ 2 * normSqQ (bstar j) := by
  have hcoeff : ∀ t : Fin k, (linComb st c t : ℚ) =
      ∑ j : Fin k, ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) * bstar j t := by
    intro t
    unfold linComb; push_cast
    simp_rw [gs.decomp, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    have hsplit : ∑ i : Fin k, (c i.val : ℚ) * mu i j =
        (c j.val : ℚ) * mu j j + ∑ i : Fin k, if j < i then (c i.val : ℚ) * mu i j else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [← Finset.sum_filter]
      have h1 : ∑ i ∈ Finset.univ.erase j, (c i.val : ℚ) * mu i j =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => j < i), (c i.val : ℚ) * mu i j := by
        symm
        apply Finset.sum_subset
        · intro i hi; exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩
        · intro i hi hnot
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          have hlt : i < j := lt_of_le_of_ne (not_lt.mp (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))) hne
          rw [gs.upper_zero i j hlt, mul_zero]
      exact h1
    rw [hsplit, gs.diag_one j, mul_one]
  rw [← normSqQ_cast]; unfold normSqQ dotQ
  simp_rw [hcoeff]
  calc ∑ t : Fin k, (∑ r : Fin k, ((c r.val : ℚ) + ∑ l : Fin k, if r < l then (c l.val : ℚ) * mu l r else 0) * bstar r t) *
        (∑ s : Fin k, ((c s.val : ℚ) + ∑ l : Fin k, if s < l then (c l.val : ℚ) * mu l s else 0) * bstar s t)
      = ∑ r : Fin k, ∑ s : Fin k,
          (((c r.val : ℚ) + ∑ l : Fin k, if r < l then (c l.val : ℚ) * mu l r else 0) *
           ((c s.val : ℚ) + ∑ l : Fin k, if s < l then (c l.val : ℚ) * mu l s else 0)) * dotQ (bstar r) (bstar s) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _; unfold dotQ; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; ring
    _ = ∑ j : Fin k, ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) ^ 2 * normSqQ (bstar j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_eq_single j]
        · unfold normSqQ; ring
        · intro s _ hne; rw [gs.orth j s hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h

set_option linter.constructorNameAsVariable false in
theorem svp_box_complete {k : Nat} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) {basis0 : Basis k} {st : LLLState k}
    (hinv : LLLInv basis0 k st) (v : Fin k → Int) (hlat : InLattice basis0 v) (hv0 : v ≠ 0)
    (hle : normSqZ v ≤ normSqZ (st.B ⟨0, hk1⟩))
    (hce : k = 12 → (normSqZ v : ℝ) ^ 12 ≤ ((15884 : ℝ) / 10000) ^ 24 * (basis0.det : ℝ) ^ 2) :
    ∃ c : Nat → Int, InBox st c ∧ linComb st c ≠ 0 ∧ normSqZ (linComb st c) = normSqZ v := by
  obtain ⟨bstar, mu, gs, hred, hlov, _, _⟩ := hinv.exists_gs
  -- 1. Express `v` in the unimodular basis `st.B`
  obtain ⟨z, hz⟩ := hlat
  obtain ⟨U, hUdet, hUB⟩ := gs.unimod
  let Uinv : Matrix (Fin k) (Fin k) Int := (U.det) • U.adjugate
  have hU_mul : U * Uinv = 1 := by
    dsimp only [Uinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases hUdet with h1 | h1 <;> simp [h1]
  let c0 : Nat → Int := fun i => if hi : i < k then ∑ r : Fin k, Uinv ⟨i, hi⟩ r * z r else 0
  have hc0_eq : linComb st c0 = v := by
    funext t
    unfold linComb
    simp_rw [hUB, c0]
    have h1 : ∑ i : Fin k, (if hi : i.val < k then ∑ r : Fin k, Uinv ⟨i.val, hi⟩ r * z r else 0) *
        (∑ s : Fin k, basis0 t s * U s i) =
        ∑ s : Fin k, basis0 t s * ∑ r : Fin k, (∑ i : Fin k, U s i * Uinv i r) * z r := by
      calc ∑ i : Fin k, (if hi : i.val < k then ∑ r : Fin k, Uinv ⟨i.val, hi⟩ r * z r else 0) *
            (∑ s : Fin k, basis0 t s * U s i)
          = ∑ i : Fin k, (∑ r : Fin k, Uinv i r * z r) * (∑ s : Fin k, basis0 t s * U s i) := by
            apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
        _ = ∑ i : Fin k, ∑ r : Fin k, ∑ s : Fin k, basis0 t s * (U s i * Uinv i r) * z r := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro s _; ring
        _ = ∑ s : Fin k, ∑ r : Fin k, ∑ i : Fin k, basis0 t s * (U s i * Uinv i r) * z r := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ s : Fin k, basis0 t s * ∑ r : Fin k, (∑ i : Fin k, U s i * Uinv i r) * z r := by
            apply Finset.sum_congr rfl; intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, hz t]
    apply Finset.sum_congr rfl; intro s _
    congr 1
    have hrow : ∀ r : Fin k, (∑ i : Fin k, U s i * Uinv i r) = (1 : Matrix (Fin k) (Fin k) Int) s r := fun r => by
      have := congrFun (congrFun hU_mul s) r
      simpa [Matrix.mul_apply] using this
    simp_rw [hrow, Matrix.one_apply]
    simp
  -- 2. Choose sign so `c (k - 1) ≥ 0`
  let sgn : Int := if c0 (k - 1) < 0 then -1 else 1
  let c : Nat → Int := fun i => sgn * c0 i
  have hc_top_nn : 0 ≤ c (k - 1) := by dsimp only [c, sgn]; split_ifs <;> omega
  have hlc_c : linComb st c = fun t => sgn * v t := by
    funext t
    have h1 := congrFun hc0_eq t
    unfold linComb at h1 ⊢
    dsimp only [c]
    simp_rw [mul_assoc, ← Finset.mul_sum, h1]
  have hnorm_c : normSqZ (linComb st c) = normSqZ v := by
    rw [hlc_c]; unfold normSqZ dotZ
    apply Finset.sum_congr rfl; intro t _
    have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    calc (sgn * v t) * (sgn * v t) = (sgn * sgn) * (v t * v t) := by ring
      _ = v t * v t := by rw [hsgn2, one_mul]
  have hne0_c : linComb st c ≠ 0 := by
    intro h0; apply hv0; funext t
    have ht := congrFun h0 t; rw [hlc_c] at ht
    simp only [Pi.zero_apply] at ht ⊢
    dsimp only [sgn] at ht; split_ifs at ht <;> omega
  -- 3. Lovász bstar ratio: `normSqQ (bstar 0) ≤ (60 / 43)^j * normSqQ (bstar j)`
  let f0 : Fin k := ⟨0, hk1⟩
  have hB0_norm : (normSqZ (st.B f0) : ℚ) = normSqQ (bstar f0) := by
    rw [gs.normSq_eq f0, Finset.sum_eq_single f0]
    · rw [gs.diag_one, one_pow, one_mul]
    · intro r _ hne
      have hgt : f0 < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
      rw [gs.upper_zero f0 r hgt]; simp
    · intro h; exact absurd (Finset.mem_univ f0) h
  have hstep_ratio : ∀ i : Fin k, (hi : i.val + 1 < k) →
      normSqQ (bstar i) ≤ (60 / 43 : ℚ) * normSqQ (bstar ⟨i.val + 1, hi⟩) := by
    intro i hi
    let i1 : Fin k := ⟨i.val + 1, hi⟩
    have hl := hlov i hi
    have hr := hred i1 hi i (by change i.val < i.val + 1; omega)
    have h4lam : 4 * (st.lam i1 i) ^ 2 ≤ (st.d (i.val + 1)) ^ 2 := by
      have habs : |2 * st.lam i1 i| ≤ st.d (i.val + 1) := by
        rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]; exact hr
      have := sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
      linarith
    have h749 : 43 * (st.d (i.val + 1)) ^ 2 ≤ 60 * (st.d i.val * st.d (i.val + 2)) := by
      unfold DELTA_NUM DELTA_DEN at hl; linarith
    have h749Q : (43 : ℚ) * (st.d (i.val + 1) : ℚ) ^ 2 ≤ 60 * ((st.d i.val : ℚ) * (st.d (i.val + 2) : ℚ)) := by
      exact_mod_cast h749
    have hd_i_pos : (0 : ℚ) < (st.d i.val : ℚ) := by exact_mod_cast gs.d_pos i.val (by omega)
    have hd_i1_pos : (0 : ℚ) < (st.d (i.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (i.val + 1) (by omega)
    have hprod_pos : (0 : ℚ) < (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) := mul_pos hd_i_pos hd_i1_pos
    have hfac : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (43 * normSqQ (bstar i)) ≤
        (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (60 * normSqQ (bstar i1)) := by
      have hL : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (43 * normSqQ (bstar i)) =
          43 * (st.d (i.val + 1) : ℚ) ^ 2 := by rw [gs.d_eq i]; ring
      have hR : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (60 * normSqQ (bstar i1)) =
          60 * ((st.d i.val : ℚ) * (st.d (i.val + 2) : ℚ)) := by rw [gs.d_eq i1]; ring
      linarith
    have h749_b := le_of_mul_le_mul_left hfac hprod_pos
    linarith
  have hpow_ratio : ∀ j : Fin k, normSqQ (bstar f0) ≤ (60 / 43 : ℚ) ^ j.val * normSqQ (bstar j) := by
    intro ⟨jv, hjv⟩
    induction jv with
    | zero => simp [f0]
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep_ratio ⟨m, by omega⟩ hjv
      have h3 : (60 / 43 : ℚ) ^ m * normSqQ (bstar ⟨m, by omega⟩) ≤
          (60 / 43 : ℚ) ^ m * ((60 / 43 : ℚ) * normSqQ (bstar ⟨m + 1, hjv⟩)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [pow_succ]; linarith
  have hpow_diff : ∀ (a b : Fin k), a.val ≤ b.val →
      normSqQ (bstar a) ≤ (60 / 43 : ℚ) ^ (b.val - a.val) * normSqQ (bstar b) := by
    intro a ⟨bv, hbv⟩ hab
    dsimp only at hab ⊢
    induction bv with
    | zero =>
      have ha0 : a = ⟨0, hbv⟩ := Fin.ext (show a.val = 0 by omega)
      rw [ha0]; simp
    | succ m ih =>
      by_cases heq : a.val = m + 1
      · have : a = ⟨m + 1, hbv⟩ := Fin.ext heq
        rw [this]; simp
      · have h1 := ih (by omega) (by omega)
        have h2 := hstep_ratio ⟨m, by omega⟩ hbv
        have h3 : (60 / 43 : ℚ) ^ (m - a.val) * normSqQ (bstar ⟨m, by omega⟩) ≤
            (60 / 43 : ℚ) ^ (m - a.val) * ((60 / 43 : ℚ) * normSqQ (bstar ⟨m + 1, hbv⟩)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hexp : m + 1 - a.val = (m - a.val) + 1 := by omega
        rw [hexp, pow_succ]; linarith
  -- 4. Prove `InBox st c`
  refine ⟨c, ?_, hne0_c, hnorm_c⟩
  intro j _
  have hterm_le : ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) ^ 2 * normSqQ (bstar j) ≤
      (normSqZ v : ℚ) := by
    have h1 : (normSqZ (linComb st c) : ℚ) = (normSqZ v : ℚ) := by rw [hnorm_c]
    rw [linComb_normSq_gs gs c] at h1
    rw [← h1]
    exact Finset.single_le_sum
      (f := fun r : Fin k => ((c r.val : ℚ) + ∑ l : Fin k, if r < l then (c l.val : ℚ) * mu l r else 0) ^ 2 * normSqQ (bstar r))
      (fun r _ => mul_nonneg (sq_nonneg _) (normSqQ_nonneg _)) (Finset.mem_univ j)
  by_cases hj11 : j.val = 11
  · -- Top level in dimension `k = 12`: use Cohn-Elkies bound to get `0 ≤ c 11 ≤ 3 = R_val 11`!
    have hk12_eq : k = 12 := by have := j.isLt; omega
    have htop : j.val + 1 = k := by omega
    have hsum0 : (∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _
      rw [if_neg]; intro hlt; have := l.isLt; change j.val < l.val at hlt; omega
    rw [hsum0, add_zero] at hterm_le
    unfold svpLo svpHi
    rw [if_pos htop, if_pos htop]
    constructor
    · rw [show j.val = k - 1 by omega]; exact hc_top_nn
    · -- Prove `c 11 ≤ 3` via `c 11 ^ 24 ≤ (15884/10000)^24 * (60/43)^66 < 4^24`
      have hdet_le_Q : (basis0.det : ℚ) ^ 2 ≤ (60 / 43 : ℚ) ^ 66 * (normSqQ (bstar j)) ^ 12 := by
        have hprod_bstar : ∏ r : Fin k, normSqQ (bstar r) = (basis0.det : ℚ) ^ 2 := by
          have h1 := gs.d_prod k le_rfl
          have h2 := gs.dk_eq_det_sq
          rw [show Finset.univ.filter (fun r : Fin k => r.val < k) = Finset.univ by ext r; simp [r.isLt]] at h1
          rw [← h1, h2]; push_cast; rfl
        rw [← hprod_bstar]
        have hprod_le : ∏ r : Fin k, normSqQ (bstar r) ≤
            ∏ r : Fin k, ((60 / 43 : ℚ) ^ (11 - r.val) * normSqQ (bstar j)) := by
          apply finset_prod_le_prod_rat
          · intro r _; exact normSqQ_nonneg _
          · intro r _
            have hle_j : r.val ≤ j.val := by have := r.isLt; omega
            simpa [hj11] using hpow_diff r j hle_j
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin] at hprod_le
        have hsum66 : ∑ r : Fin k, (11 - r.val) = 66 := by
          rw [Fin.sum_univ_eq_sum_range (fun x => 11 - x) k, hk12_eq]; decide
        rw [hsum66] at hprod_le
        have hpow_k : normSqQ (bstar j) ^ k = normSqQ (bstar j) ^ 12 :=
          congrArg (fun n => normSqQ (bstar j) ^ n) hk12_eq
        rwa [hpow_k] at hprod_le
      have hdet_le_R : (basis0.det : ℝ) ^ 2 ≤ (60 / 43 : ℝ) ^ 66 * (normSqQ (bstar j) : ℝ) ^ 12 := by
        have h := (Rat.cast_le (K := ℝ)).mpr hdet_le_Q
        simp only [Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast] at h
        exact h
      have hterm_R : (c j.val : ℝ) ^ 2 * (normSqQ (bstar j) : ℝ) ≤ (normSqZ v : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr hterm_le
        simp only [Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast] at h
        exact h
      have hbj_pos_R : (0 : ℝ) < (normSqQ (bstar j) : ℝ) := by exact_mod_cast gs.norm_pos j
      have hpow12 : ((c j.val : ℝ) ^ 2) ^ 12 * (normSqQ (bstar j) : ℝ) ^ 12 ≤
          ((15884 : ℝ) / 10000) ^ 24 * (60 / 43 : ℝ) ^ 66 * (normSqQ (bstar j) : ℝ) ^ 12 := by
        calc ((c j.val : ℝ) ^ 2) ^ 12 * (normSqQ (bstar j) : ℝ) ^ 12
            = ((c j.val : ℝ) ^ 2 * (normSqQ (bstar j) : ℝ)) ^ 12 := by rw [mul_pow]
          _ ≤ (normSqZ v : ℝ) ^ 12 := pow_le_pow_left₀ (by positivity) hterm_R 12
          _ ≤ ((15884 : ℝ) / 10000) ^ 24 * (basis0.det : ℝ) ^ 2 := hce hk12_eq
          _ ≤ ((15884 : ℝ) / 10000) ^ 24 * ((60 / 43 : ℝ) ^ 66 * (normSqQ (bstar j) : ℝ) ^ 12) :=
              mul_le_mul_of_nonneg_left hdet_le_R (by positivity)
          _ = ((15884 : ℝ) / 10000) ^ 24 * (60 / 43 : ℝ) ^ 66 * (normSqQ (bstar j) : ℝ) ^ 12 := by ring
      have hc24_le : (c j.val : ℝ) ^ 24 ≤ ((15884 : ℝ) / 10000) ^ 24 * (60 / 43 : ℝ) ^ 66 := by
        have h := le_of_mul_le_mul_right hpow12 (pow_pos hbj_pos_R 12)
        rw [← pow_mul] at h; exact h
      have hnum_lt : ((15884 : ℝ) / 10000) ^ 24 * (60 / 43 : ℝ) ^ 66 < (4 : ℝ) ^ 24 := by norm_num
      have hc_lt4 : (c j.val : ℝ) < 4 := by
        by_contra hge
        have h4le : (4 : ℝ) ≤ (c j.val : ℝ) := not_lt.mp hge
        have h4pow : (4 : ℝ) ^ 24 ≤ (c j.val : ℝ) ^ 24 := pow_le_pow_left₀ (by norm_num) h4le 24
        linarith
      have hc_lt4_z : c j.val < 4 := by exact_mod_cast hc_lt4
      have hR11 : R_val j.val = 3 := by rw [hj11]; rfl
      rw [hR11]; omega
  · -- `j.val < 11`: pure LLL ratio bound `4 * (60/43)^j < (2 * R_val j + 1)^2`
    have hj_lt11 : j.val < 11 := by have := j.isLt; omega
    have hterm_leB0 : ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) ^ 2 * normSqQ (bstar j) ≤
        (normSqZ (st.B f0) : ℚ) := hterm_le.trans (by exact_mod_cast hle)
    have hsq_lt : ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) ^ 2 <
        (((2 * R_val j.val + 1 : Nat) : ℚ) / 2) ^ 2 := by
      have hbj_pos : 0 < normSqQ (bstar j) := gs.norm_pos j
      have hdiv_le : ((c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) ^ 2 ≤
          (60 / 43 : ℚ) ^ j.val := by
        have h2 := hterm_leB0.trans (hB0_norm ▸ hpow_ratio j)
        exact le_of_mul_le_mul_right h2 hbj_pos
      have hR := R_val_spec j.val hj_lt11
      have hR' : (60 / 43 : ℚ) ^ j.val < (((2 * R_val j.val + 1 : Nat) : ℚ) / 2) ^ 2 := by linarith
      exact lt_of_le_of_lt hdiv_le hR'
    have habs_lt : |(c j.val : ℚ) + ∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0| <
        (R_val j.val : ℚ) + 1 / 2 := by
      have hnn : (0 : ℚ) ≤ ((2 * R_val j.val + 1 : Nat) : ℚ) / 2 := by positivity
      have h1 := abs_lt_of_sq_lt_sq hsq_lt hnn
      have h2 : ((2 * R_val j.val + 1 : Nat) : ℚ) / 2 = (R_val j.val : ℚ) + 1 / 2 := by push_cast; ring
      linarith
    by_cases htop : j.val + 1 = k
    · -- Top level `j.val = k - 1`: no `l > j`
      have hsum0 : (∑ l : Fin k, if j < l then (c l.val : ℚ) * mu l j else 0) = 0 := by
        apply Finset.sum_eq_zero; intro l _
        rw [if_neg]; intro hlt; have := l.isLt; change j.val < l.val at hlt; omega
      rw [hsum0, add_zero] at habs_lt
      unfold svpLo svpHi
      rw [if_pos htop, if_pos htop]
      have hj_eq : j.val = k - 1 := by omega
      constructor
      · rw [hj_eq]; exact hc_top_nn
      · have hlt_int : (c j.val : ℚ) < (R_val j.val : ℚ) + 1 := by
          have := (abs_lt.mp habs_lt).2; linarith
        have hlt_z : c j.val < (R_val j.val : Int) + 1 := by exact_mod_cast hlt_int
        omega
    · -- Lower level `j.val + 1 < k`
      have hd_pos : 0 < st.d (j.val + 1) := gs.d_pos (j.val + 1) (by omega)
      have hdQ_ne : (st.d (j.val + 1) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
      have hmu_eq : ∑ l : Fin k, (if j < l then (c l.val : ℚ) * mu l j else 0) =
          (svpCenterSum st j c : ℚ) / (st.d (j.val + 1) : ℚ) := by
        unfold svpCenterSum; push_cast
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro l _
        split_ifs with hl
        · rw [gs.lam_eq l j hl]; field_simp [hdQ_ne]
        · simp
      have hdist_x : |(c j.val : ℚ) - ((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ)| <
          (R_val j.val : ℚ) + 1 / 2 := by
        have heq : (c j.val : ℚ) - ((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ) =
            (c j.val : ℚ) + ∑ l : Fin k, (if j < l then (c l.val : ℚ) * mu l j else 0) := by
          rw [hmu_eq, Int.cast_neg]; ring
        rw [heq]; exact habs_lt
      have hdist_cen : |(svpCenter st j c : ℚ) - ((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ)| ≤ 1 / 2 :=
        rdivInt_dist_le_half (-svpCenterSum st j c) (st.d (j.val + 1)) hd_pos
      have hdiff_lt : |(c j.val : ℚ) - (svpCenter st j c : ℚ)| < (R_val j.val : ℚ) + 1 := by
        have htri : |(c j.val : ℚ) - (svpCenter st j c : ℚ)| ≤
            |(c j.val : ℚ) - ((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ)| +
            |(svpCenter st j c : ℚ) - ((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ)| := by
          have := abs_sub_le (c j.val : ℚ) (((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ)) (svpCenter st j c : ℚ)
          rw [abs_sub_comm (((-svpCenterSum st j c : Int) : ℚ) / (st.d (j.val + 1) : ℚ)) (svpCenter st j c : ℚ)] at this
          exact this
        linarith
      have hdiff_z : |c j.val - svpCenter st j c| < (R_val j.val : Int) + 1 := by exact_mod_cast hdiff_lt
      unfold svpLo svpHi
      rw [if_neg htop, if_neg htop]
      rw [abs_lt] at hdiff_z
      omega

-- ============================================================================
-- 4. Final Quality Theorems (`γ = 15884 / 10000` for ALL `1 ≤ k ≤ 12`)
-- ============================================================================

theorem svp_best_quality {k : Nat} (hk7 : 7 ≤ k) (hk12 : k ≤ 12) {basis0 : Basis k}
    (hdet : basis0.det ≠ 0) (hfit : EntriesFit 19 basis0) {st : LLLState k}
    (hinv : LLLInv basis0 k st) (bestV : Fin k → Int)
    (hlat : InLattice basis0 bestV) (hne0 : bestV ≠ 0)
    (hleB0 : normSqZ bestV ≤ normSqZ (st.B ⟨0, by omega⟩))
    (hmin : ∀ c : Nat → Int, InBox st c → linComb st c ≠ 0 → normSqZ bestV ≤ normSqZ (linComb st c)) :
    HermiteShortVector 15884 10000 basis0 bestV ∧
    ∀ t : Fin k, -(2 : Int) ^ 63 ≤ bestV t ∧ bestV t < (2 : Int) ^ 63 := by
  obtain ⟨bstar, mu, gs, _, _, _, _⟩ := hinv.exists_gs
  have hk1 : 1 ≤ k := by omega
  let f0 : Fin k := ⟨0, hk1⟩
  -- 1. Coordinate fit in signed 64-bit (`|bestV t| ≤ 2^21 < 2^63`)
  have hB0_norm : normSqZ (st.B f0) = st.d 1 := by
    have hQ : (normSqZ (st.B f0) : ℚ) = (st.d 1 : ℚ) := by
      rw [gs.normSq_eq f0, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul, Finset.sum_eq_single f0]
      · rw [gs.diag_one, one_pow, one_mul]
      · intro r _ hne
        have hgt : f0 < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [gs.upper_zero f0 r hgt]; simp
      · intro h; exact absurd (Finset.mem_univ f0) h
    exact_mod_cast hQ
  have hcoord64 : ∀ t : Fin k, -(2 : Int) ^ 63 ≤ bestV t ∧ bestV t < (2 : Int) ^ 63 := by
    intro t
    have h1 : bestV t * bestV t ≤ (2 : Int) ^ 42 := by
      have := ((coord_sq_le_normSqZ bestV t).trans hleB0).trans (hB0_norm.symm ▸ gs.d_bound 1 hk1)
      simpa [M0_INT] using this
    have h2 : |bestV t| ≤ (2 : Int) ^ 21 := by
      have hsq : (bestV t) ^ 2 ≤ ((2 : Int) ^ 21) ^ 2 := by rw [sq]; linarith
      exact abs_le_of_sq_le_sq hsq (by positivity)
    have h3 : (2 : Int) ^ 21 < (2 : Int) ^ 63 := by norm_num
    have := abs_le.mp h2; omega
  -- 2. Cohn-Elkies shortest vector bound
  obtain ⟨z, _, hv_ne0, hv_lat, hv_len⟩ := cohn_elkies_shortest_vector hk7 hk12 basis0 hdet hfit
  set vCE : Fin k → Int := fun t => ∑ i : Fin k, basis0 t i * z i
  have hce12 : k = 12 → (normSqZ vCE : ℝ) ^ 12 ≤ ((15884 : ℝ) / 10000) ^ 24 * (basis0.det : ℝ) ^ 2 := by
    intro hk_eq
    unfold HermiteLengthBound at hv_len
    rw [← normSqZ_eq_squaredNorm] at hv_len
    have hv_nn : (0 : ℝ) ≤ (normSqZ vCE : ℝ) := by exact_mod_cast normSqZ_nonneg vCE
    have hdet_pos : (0 : ℝ) < (|basis0.det| : ℝ) := by
      have : (0 : Int) < |basis0.det| := abs_pos.mpr hdet
      exact_mod_cast this
    have hpow24 : (Real.sqrt (normSqZ vCE : ℝ)) ^ 24 ≤
        ((15884 : ℝ) / 10000 * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 24 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_len 24
    have hL : (Real.sqrt (normSqZ vCE : ℝ)) ^ 24 = (normSqZ vCE : ℝ) ^ 12 := by
      rw [show (24 : Nat) = 2 * 12 by decide, pow_mul, Real.sq_sqrt hv_nn]
    have hR : ((15884 : ℝ) / 10000 * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 24 =
        ((15884 : ℝ) / 10000) ^ 24 * (basis0.det : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)), ← Real.rpow_mul (le_of_lt hdet_pos)]
      have hexp : (k : ℝ)⁻¹ * ((24 : Nat) : ℝ) = (2 : ℝ) := by rw [hk_eq]; norm_num
      rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      congr 1
      rw [show (|basis0.det| : ℝ) = |(basis0.det : ℝ)| by exact_mod_cast rfl, sq_abs]
    rwa [hL, hR] at hpow24
  have hbest_le_vCE : normSqZ bestV ≤ normSqZ vCE := by
    by_cases hle : normSqZ vCE ≤ normSqZ (st.B f0)
    · obtain ⟨c, hcbox, hcne0, hcnorm⟩ := svp_box_complete hk1 hk12 hinv vCE hv_lat hv_ne0 hle hce12
      rw [← hcnorm]; exact hmin c hcbox hcne0
    · dsimp only [f0] at hle; omega
  refine ⟨⟨hne0, hlat, ?_⟩, hcoord64⟩
  unfold HermiteLengthBound at hv_len ⊢
  rw [← normSqZ_eq_squaredNorm] at hv_len ⊢
  have hsqrt_le : Real.sqrt (normSqZ bestV : ℝ) ≤ Real.sqrt (normSqZ vCE : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hbest_le_vCE)
  exact hsqrt_le.trans hv_len

/-- For `1 ≤ k ≤ 6`, `δ = 29 / 30` LLL already achieves `γ ≤ (60/43)^(5/4) < 1.517 < 1.5884`! -/
theorem lll_le6_quality {k : Nat} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {basis0 : Basis k}
    (hdet : basis0.det ≠ 0) {st : LLLState k} (hinv : LLLInv basis0 k st) :
    HermiteShortVector 15884 10000 basis0 (st.B ⟨0, hk1⟩) ∧
    ∀ t : Fin k, -(2 : Int) ^ 63 ≤ st.B ⟨0, hk1⟩ t ∧ st.B ⟨0, hk1⟩ t < (2 : Int) ^ 63 := by
  have hk12 : k ≤ 12 := by omega
  obtain ⟨bstar, mu, gs, hred, hlov, _, _⟩ := hinv.exists_gs
  let f0 : Fin k := ⟨0, hk1⟩
  have hqual := lll_final_quality hk1 hk12 hdet hinv
  refine ⟨⟨hqual.1.1, hqual.1.2.1, ?_⟩, hqual.2⟩
  have hB0_norm : normSqZ (st.B f0) = st.d 1 := by
    have hQ : (normSqZ (st.B f0) : ℚ) = (st.d 1 : ℚ) := by
      rw [gs.normSq_eq f0, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul, Finset.sum_eq_single f0]
      · rw [gs.diag_one, one_pow, one_mul]
      · intro r _ hne
        have hgt : f0 < r := by change 0 < r.val; have : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [gs.upper_zero f0 r hgt]; simp
      · intro h; exact absurd (Finset.mem_univ f0) h
    exact_mod_cast hQ
  have hB0_pos : 0 < normSqZ (st.B f0) := by rw [hB0_norm]; exact gs.d_pos 1 hk1
  have hstep_ratio : ∀ i : Fin k, (hi : i.val + 1 < k) →
      normSqQ (bstar i) ≤ (60 / 43 : ℚ) * normSqQ (bstar ⟨i.val + 1, hi⟩) := by
    intro i hi
    let i1 : Fin k := ⟨i.val + 1, hi⟩
    have hl := hlov i hi
    have hr := hred i1 hi i (by change i.val < i.val + 1; omega)
    have h4lam : 4 * (st.lam i1 i) ^ 2 ≤ (st.d (i.val + 1)) ^ 2 := by
      have habs : |2 * st.lam i1 i| ≤ st.d (i.val + 1) := by
        rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)]; exact hr
      have := sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
      linarith
    have h749 : 43 * (st.d (i.val + 1)) ^ 2 ≤ 60 * (st.d i.val * st.d (i.val + 2)) := by
      unfold DELTA_NUM DELTA_DEN at hl; linarith
    have h749Q : (43 : ℚ) * (st.d (i.val + 1) : ℚ) ^ 2 ≤ 60 * ((st.d i.val : ℚ) * (st.d (i.val + 2) : ℚ)) := by
      exact_mod_cast h749
    have hd_i_pos : (0 : ℚ) < (st.d i.val : ℚ) := by exact_mod_cast gs.d_pos i.val (by omega)
    have hd_i1_pos : (0 : ℚ) < (st.d (i.val + 1) : ℚ) := by exact_mod_cast gs.d_pos (i.val + 1) (by omega)
    have hfac : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (43 * normSqQ (bstar i)) ≤
        (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (60 * normSqQ (bstar i1)) := by
      have hL : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (43 * normSqQ (bstar i)) =
          43 * (st.d (i.val + 1) : ℚ) ^ 2 := by rw [gs.d_eq i]; ring
      have hR : (st.d i.val : ℚ) * (st.d (i.val + 1) : ℚ) * (60 * normSqQ (bstar i1)) =
          60 * ((st.d i.val : ℚ) * (st.d (i.val + 2) : ℚ)) := by rw [gs.d_eq i1]; ring
      linarith
    have := le_of_mul_le_mul_left hfac (mul_pos hd_i_pos hd_i1_pos)
    linarith
  have hpow_ratio : ∀ j : Fin k, normSqQ (bstar f0) ≤ (60 / 43 : ℚ) ^ j.val * normSqQ (bstar j) := by
    intro ⟨jv, hjv⟩
    induction jv with
    | zero => simp [f0]
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep_ratio ⟨m, by omega⟩ hjv
      have h3 : (60 / 43 : ℚ) ^ m * normSqQ (bstar ⟨m, by omega⟩) ≤
          (60 / 43 : ℚ) ^ m * ((60 / 43 : ℚ) * normSqQ (bstar ⟨m + 1, hjv⟩)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [pow_succ]; linarith
  have hprod_Q : (normSqZ (st.B f0) : ℚ) ^ k ≤ (60 / 43 : ℚ) ^ (k * (k - 1) / 2) * (basis0.det : ℚ) ^ 2 := by
    have hb0Q : (normSqZ (st.B f0) : ℚ) = normSqQ (bstar f0) := by
      rw [hB0_norm, gs.d_eq f0, gs.d_zero, Int.cast_one, one_mul]
    rw [hb0Q]
    have hprod_le : ∏ j : Fin k, normSqQ (bstar f0) ≤
        ∏ j : Fin k, ((60 / 43 : ℚ) ^ j.val * normSqQ (bstar j)) := by
      apply finset_prod_le_prod_rat
      · intro _ _; exact normSqQ_nonneg _
      · intro j _; exact hpow_ratio j
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum] at hprod_le
    have hsum_j : ∑ j : Fin k, j.val = k * (k - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) k]; exact Finset.sum_range_id k
    have hprod_bstar : ∏ j : Fin k, normSqQ (bstar j) = (basis0.det : ℚ) ^ 2 := by
      have h1 := gs.d_prod k le_rfl
      have h2 := gs.dk_eq_det_sq
      rw [show Finset.univ.filter (fun r : Fin k => r.val < k) = Finset.univ by ext r; simp [r.isLt]] at h1
      rw [← h1, h2]; push_cast; rfl
    rw [hsum_j, hprod_bstar] at hprod_le; exact hprod_le
  unfold HermiteLengthBound
  rw [← normSqZ_eq_squaredNorm]
  have hRHS_nn : (0 : ℝ) ≤ (15884 : ℝ) / (10000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹) := by positivity
  have hdet_pos : (0 : ℝ) < (|basis0.det| : ℝ) := by
    have : (0 : Int) < |basis0.det| := abs_pos.mpr hdet
    exact_mod_cast this
  suffices hpow4k : (Real.sqrt (normSqZ (st.B f0) : ℝ)) ^ (4 * k) ≤
      ((15884 : ℝ) / (10000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) by
    by_contra hlt
    have hgt : ((15884 : ℝ) / (10000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) <
        (Real.sqrt (normSqZ (st.B f0) : ℝ)) ^ (4 * k) :=
      pow_lt_pow_left₀ (not_le.mp hlt) hRHS_nn (by omega)
    linarith
  have hL_eq : (Real.sqrt (normSqZ (st.B f0) : ℝ)) ^ (4 * k) = ((normSqZ (st.B f0) : ℝ) ^ k) ^ 2 := by
    rw [show 4 * k = 2 * (2 * k) by omega, pow_mul, Real.sq_sqrt (by exact_mod_cast le_of_lt hB0_pos),
        show 2 * k = k * 2 by omega, pow_mul]
  have hR_eq : ((15884 : ℝ) / (10000 : ℝ) * (|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (4 * k) =
      ((15884 : ℝ) / (10000 : ℝ)) ^ (4 * k) * ((basis0.det : ℝ) ^ 2) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((|basis0.det| : ℝ) ^ ((k : ℝ)⁻¹)), ← Real.rpow_mul (le_of_lt hdet_pos)]
    have hexp : (k : ℝ)⁻¹ * ((4 * k : Nat) : ℝ) = (4 : ℝ) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk_ne]
    rw [hexp, show (4 : ℝ) = ((4 : Nat) : ℝ) by norm_num, Real.rpow_natCast,
        show (|basis0.det| : ℝ) ^ 4 = ((basis0.det : ℝ) ^ 2) ^ 2 by
          rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, sq_abs]]
  rw [hL_eq, hR_eq]
  have hprod_R : (normSqZ (st.B f0) : ℝ) ^ k ≤ (60 / 43 : ℝ) ^ (k * (k - 1) / 2) * (basis0.det : ℝ) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hprod_Q
    simp only [Rat.cast_pow, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast] at h
    exact h
  have hprod_sq : ((normSqZ (st.B f0) : ℝ) ^ k) ^ 2 ≤
      ((60 / 43 : ℝ) ^ (k * (k - 1) / 2)) ^ 2 * ((basis0.det : ℝ) ^ 2) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hprod_R 2
  have hconst_le : ((60 / 43 : ℝ) ^ (k * (k - 1) / 2)) ^ 2 ≤ ((15884 : ℝ) / (10000 : ℝ)) ^ (4 * k) := by
    rw [← pow_mul]
    have hexp2 : k * (k - 1) / 2 * 2 = k * (k - 1) := by
      have heven : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
      exact Nat.div_mul_cancel heven
    rw [hexp2]
    have hpow5 : (60 / 43 : ℝ) ^ (k * (k - 1)) ≤ ((60 / 43 : ℝ) ^ 5) ^ k := by
      rw [← pow_mul, mul_comm 5 k]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k (by omega))
    have hbase : (60 / 43 : ℝ) ^ 5 ≤ ((15884 : ℝ) / (10000 : ℝ)) ^ 4 := by norm_num
    calc (60 / 43 : ℝ) ^ (k * (k - 1))
        ≤ ((60 / 43 : ℝ) ^ 5) ^ k := hpow5
      _ ≤ (((15884 : ℝ) / (10000 : ℝ)) ^ 4) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      _ = ((15884 : ℝ) / (10000 : ℝ)) ^ (4 * k) := by rw [← pow_mul]
  exact hprod_sq.trans (mul_le_mul_of_nonneg_right hconst_le (by positivity))

-- ============================================================================
-- 5. Exact SVP Subtree Cycle Budget (`k ≤ 12`)
-- ============================================================================

def boxWidth (k lvl : Nat) : Nat :=
  if lvl + 1 = k then R_val lvl + 1 else 2 * R_val lvl + 1

def C_SVP_ENTER_0 : Nat := 180
def C_SVP_ENTER : Nat := 8700
def C_SVP_LEAF : Nat := 1600

def svpSubBudget (k : Nat) : Nat → Nat
  | 0 => C_SVP_ENTER_0 + boxWidth k 0 * C_SVP_LEAF
  | lvl + 1 => C_SVP_ENTER + boxWidth k (lvl + 1) * (svpSubBudget k lvl + 100)

theorem svpSubBudget_le (k : Nat) (hk7 : 7 ≤ k) (hk12 : k ≤ 12) :
    svpSubBudget k (k - 1) ≤ 1820000000000 := by
  interval_cases k <;> decide

end HermiteSVP.LLL12
