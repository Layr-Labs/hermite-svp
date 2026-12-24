import Submission.AepsPhaseRunner
import Submission.AepsExecCore

/-!
# Pure-Math AEPS Phase Invariants & Bounds for `dim-33`

Split out of `Submission.AepsDim33Wire` so pure-math proofs (`PhaseTrack`,
`trackOpsOk_dim33`, `BasisPhaseInv`, `AepsPhaseInv`, `SvpMinAt`,
`primal_euclid_gsSqQ_window_le`, etc.) compile in parallel with RV64IM
execution modules (`GenBareiss`, `BlockLLL`, `PrimalBlockEnum`, `AepsExec`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsDim33Wire

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.EuclidAsm
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds HermiteSVP.AepsOpClosure
open HermiteSVP.AepsWindowCerts HermiteSVP.AepsPhasedClosure HermiteSVP.AepsPhaseRunner
open HermiteSVP.Dim33Schedules HermiteSVP.Compose
open HermiteSVP.ScheduleSoundness

theorem gsSqQ_pos {k : ℕ} (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (ht : t < k) : 0 < gsSqQ B t ht :=
  (bStar_props B hdet t ht).2.1

theorem natAbs_sq_eq_sq_q (z : ℤ) : (z.natAbs : ℚ) ^ 2 = (z : ℚ) ^ 2 := by
  rcases Int.natAbs_eq z with h | h
  · have hq : (z : ℚ) = (z.natAbs : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) h; simpa using this
    rw [hq]
  · have hq : (z : ℚ) = -(z.natAbs : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) h; simpa using this
    rw [hq, neg_sq]

theorem gsSqQ_le_rowSqQ {k : ℕ} (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (ht : t < k) : gsSqQ B t ht ≤ rowSqQ B t ht := by
  rw [rowSqQ_eq_bStar_sum B hdet ht]
  have hnn : 0 ≤ ∑ l : Fin t, gsMuQ B t l.val ht (by omega) ^ 2 * gsSqQ B l.val (by omega) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (gsSqQ_pos B hdet (by omega)).le
  linarith

theorem rowTr_one_eq {k : ℕ} (B : Fin k → Fin k → ℤ) : rowTr B 1 = B := by
  funext r c; simp [rowTr, Matrix.one_apply]

theorem sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ∑ i : Fin n, f i = ∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

theorem gsDot_row_bStar_self {k : ℕ} (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (ht : t < k) :
    gsDot (fun col => (B ⟨t, ht⟩ col : ℚ)) (bStar B t ht) = gsSqQ B t ht := by
  unfold gsSqQ; unfold gsDot
  simp_rw [row_eq_bStar_sum_Ico B ht, add_mul, Finset.sum_add_distrib]
  have hz : ∑ col : Fin k, (∑ s : Fin t, gsMuQ B t s.val ht (by omega) *
      bStar B s.val (by omega) col) * bStar B t ht col = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h2 : ∑ col : Fin k, gsMuQ B t s.val ht (by omega) * bStar B s.val (by omega) col *
        bStar B t ht col =
        gsMuQ B t s.val ht (by omega) * gsDot (bStar B s.val (by omega)) (bStar B t ht) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
    rw [h2, gsDot_comm, (bStar_props B hdet t ht).1 s.val s.isLt, mul_zero]
  linarith

theorem gsDot_row_bStar_eq_zero_of_lt {k : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) {t s : ℕ} (ht : t < k) (hs : s < k) (hts : t < s) :
    gsDot (fun col => (B ⟨t, ht⟩ col : ℚ)) (bStar B s hs) = 0 := by
  unfold gsDot
  simp_rw [row_eq_bStar_sum_Ico B ht, add_mul, Finset.sum_add_distrib]
  have hz1 : ∑ col : Fin k, bStar B t ht col * bStar B s hs col = 0 := by
    change gsDot (bStar B t ht) (bStar B s hs) = 0
    rw [gsDot_comm]; exact (bStar_props B hdet s hs).1 t hts
  have hz2 : ∑ col : Fin k, (∑ r : Fin t, gsMuQ B t r.val ht (by omega) *
      bStar B r.val (by omega) col) * bStar B s hs col = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h2 : ∑ col : Fin k, gsMuQ B t r.val ht (by omega) * bStar B r.val (by omega) col *
        bStar B s hs col =
        gsMuQ B t r.val ht (by omega) * gsDot (bStar B r.val (by omega)) (bStar B s hs) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
    rw [h2, gsDot_comm, (bStar_props B hdet s hs).1 r.val (by omega), mul_zero]
  linarith


/-! ## 3. Size-Reduced Entry Bounds (`M_B = 18 * 2^25` & `M_B = 3 * 2^30`) -/

section EntryBounds

variable {k : ℕ}

/-- Any basis row with `rowSqQ B r ≤ M_sq` and `M_sq ≤ M_B^2` satisfies `(B r col).natAbs ≤ M_B`. -/
theorem natAbs_le_of_rowSqQ_le (B : Fin k → Fin k → ℤ) {r : ℕ} (hr : r < k)
    {M_sq : ℚ} {M_B : ℕ} (hrow : rowSqQ B r hr ≤ M_sq) (hM : M_sq ≤ (M_B : ℚ) ^ 2) :
    ∀ col : Fin k, (B ⟨r, hr⟩ col).natAbs ≤ M_B := by
  intro col
  have hsq : ((B ⟨r, hr⟩ col).natAbs : ℚ) ^ 2 ≤ (M_B : ℚ) ^ 2 := by
    have h1 : (B ⟨r, hr⟩ col : ℚ) ^ 2 ≤ rowSqQ B r hr := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (f := fun c : Fin k => (B ⟨r, hr⟩ c : ℚ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ col)
    have h2 : ((B ⟨r, hr⟩ col).natAbs : ℚ) ^ 2 = (B ⟨r, hr⟩ col : ℚ) ^ 2 :=
      natAbs_sq_eq_sq_q (B ⟨r, hr⟩ col)
    linarith
  have hleQ : ((B ⟨r, hr⟩ col).natAbs : ℚ) ≤ (M_B : ℚ) := by
    nlinarith [Nat.cast_nonneg (α := ℚ) (B ⟨r, hr⟩ col).natAbs, Nat.cast_nonneg (α := ℚ) M_B]
  exact_mod_cast hleQ

/-- General `PrimalSvp` entry bound (`M_gs = 2^59` ⇒ `rowSqQ ≤ 9 * 2^59` ⇒ `|B r col| ≤ 3 * 2^30`),
with `9821 * (3 * 2^30) < 2^63` and `33 * (9821 * (3 * 2^30))^2 ≤ 2^108`. -/
theorem aeps_primal_entry_caps :
    9821 * (3 * 2 ^ 30) < 2 ^ 63 ∧
    (33 : ℚ) * ((9821 * (3 * 2 ^ 30) : ℕ) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 108 := by
  constructor <;> norm_num

end EntryBounds

/-! ## 6. Schedule Phase Tracker, `AepsPhaseInv`, and Unconditional `dim-33` Certificate -/

section Dim33PhasedClosure

/-- Integer `99/100`-Lovász + size-reduction at index `t` implies `gsSqQ B (t - 1) ≤ (50 / 37) * gsSqQ B t`. -/
theorem lovasz_step_of_minorB {k : ℕ} (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (ht1 : 1 ≤ t) (htk : t < k)
    (hred : 2 * |minorB (gramMat B) (t - 1) t (t - 1)| ≤ bD (gramMat B) t)
    (hlov : (99 : ℤ) * bD (gramMat B) t ^ 2 -
        (100 : ℤ) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) :
    gsSqQ B (t - 1) (by omega) ≤ ((50 : ℚ) / 37) * gsSqQ B t htk := by
  have hgs1 : gsSqQ B (t - 1) (by omega) = (bD (gramMat B) t : ℚ) / (bD (gramMat B) (t - 1) : ℚ) := by
    have := gsSqQ_eq_bD_div B hdet (j := t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  have hgs2 : gsSqQ B t htk = (bD (gramMat B) (t + 1) : ℚ) / (bD (gramMat B) t : ℚ) :=
    gsSqQ_eq_bD_div B hdet htk
  have hD_tm1 : (0 : ℚ) < (bD (gramMat B) (t - 1) : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega)
  have hD_t : (0 : ℚ) < (bD (gramMat B) t : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega)
  have hredQ : (2 : ℚ) * |(minorB (gramMat B) (t - 1) t (t - 1) : ℚ)| ≤ (bD (gramMat B) t : ℚ) := by
    exact_mod_cast hred
  have hlovQ : (99 : ℚ) * (bD (gramMat B) t : ℚ) ^ 2 -
      (100 : ℚ) * (minorB (gramMat B) (t - 1) t (t - 1) : ℚ) ^ 2 ≤
      (100 : ℚ) * ((bD (gramMat B) (t + 1) : ℚ) * (bD (gramMat B) (t - 1) : ℚ)) := by
    exact_mod_cast hlov
  rw [hgs1, hgs2]
  generalize (bD (gramMat B) (t - 1) : ℚ) = D0 at hD_tm1 hlovQ ⊢
  generalize (bD (gramMat B) t : ℚ) = D1 at hD_t hredQ hlovQ ⊢
  generalize (bD (gramMat B) (t + 1) : ℚ) = D2 at hlovQ ⊢
  generalize (minorB (gramMat B) (t - 1) t (t - 1) : ℚ) = M at hredQ hlovQ
  have hmsq : M ^ 2 ≤ D1 ^ 2 / 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hredQ 2
    rw [mul_pow, sq_abs] at h1
    linarith
  have h74 : (74 : ℚ) * D1 ^ 2 ≤ (100 : ℚ) * (D2 * D0) := by linarith
  rw [div_le_iff₀ hD_tm1]
  have hmul : D1 ≤ ((50 : ℚ) / 37) * D2 * D0 / D1 := (le_div_iff₀ hD_t).mpr (by nlinarith)
  have hdiv : ((50 : ℚ) / 37) * (D2 / D1) * D0 = ((50 : ℚ) / 37) * D2 * D0 / D1 := by ring
  linarith

/-- Chain `lovasz_step_of_minorB` across `[a, c)` to get `gsSqQ B l ≤ (50/37)^(j - l) * gsSqQ B j`. -/
theorem lovasz_chain_of_minorB {k a c l j : ℕ} (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    (hal : a ≤ l) (hlj : l ≤ j) (hjc : j < c)
    (hred : ∀ t, a + 1 ≤ t → t < c → 2 * |minorB (gramMat B) (t - 1) t (t - 1)| ≤ bD (gramMat B) t)
    (hlov : ∀ t, a + 1 ≤ t → t < c →
      (99 : ℤ) * bD (gramMat B) t ^ 2 - (100 : ℤ) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1)))
    (hck : c ≤ k := by omega) :
    gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by
  induction hd : j - l generalizing l with
  | zero =>
    have : l = j := by omega
    subst this; simp
  | succ d ih =>
    have hstep := lovasz_step_of_minorB B hdet (t := l + 1) (by omega) (by omega)
      (by simpa using hred (l + 1) (by omega) (by omega))
      (by simpa using hlov (l + 1) (by omega) (by omega))
    have hrest := ih (l := l + 1) (by omega) (by omega) (by omega)
    calc gsSqQ B l (by omega)
        ≤ ((50 : ℚ) / 37) * gsSqQ B (l + 1) (by omega) := by simpa using hstep
      _ ≤ ((50 : ℚ) / 37) * (((50 : ℚ) / 37) ^ d * gsSqQ B j (by omega)) :=
          mul_le_mul_of_nonneg_left hrest (by norm_num)
      _ = ((50 : ℚ) / 37) ^ (d + 1) * gsSqQ B j (by omega) := by rw [pow_succ']; ring

/-- Direct `SrRowDirectCert` for row `a` right after `primal_euclid_insert(a, c)` (`c ≤ 32, c - a ≤ 16`). -/
theorem primal_row_a_srRowDirectCert {k a c : ℕ} (B0 B' : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hac : a < c) (hck : c ≤ k) (hc32 : c ≤ 32) (hd16 : c - a ≤ 16)
    (hpre : ∀ r (hr : r < a), ∀ col : Fin k, B' ⟨r, by omega⟩ col = B0 ⟨r, by omega⟩ col)
    (hμ : ∀ r s : ℕ, r < c → s < r → |muN B0 r s| ≤ (1 : ℚ) / 2)
    (hlov : ∀ s (has : a ≤ s) (hsc : s < c),
      gsSqQ B0 a (by omega) ≤ ((50 : ℚ) / 37) ^ (s - a) * gsSqQ B0 s (by omega))
    (g : ℤ) (x : ℕ → ℤ) (hg : g ≠ 0)
    (hrow_a : ∀ col : Fin k, g * B' ⟨a, by omega⟩ col =
      ∑ t ∈ Finset.Ico a c, if h : t < k then x t * B0 ⟨t, h⟩ col else 0)
    (hpr : primalSqNormQ B0 a c x ≤ gsSqQ B0 a (by omega)) :
    SrRowDirectCert B' a (by omega) := by
  have hak : a < k := by omega
  let Sx : ℚ := ∑ t ∈ Finset.Ico a c, |(x t : ℚ)|
  have hSx_le : Sx ≤ ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - a) * ((3 : ℚ) / 2) ^ (c - 1 - a) :=
    primal_x_tail_sum_le B0 hdet0 (p := a) (j := a) (c := c) le_rfl hac hck hμ hlov x hpr
  let M_mu : ℚ := ((7 : ℚ) / 6) * ((7 : ℚ) / 6) ^ (c - 1 - a) * ((3 : ℚ) / 2) ^ (c - 1 - a)
  have hcomb : ((3 : ℚ) / 2) ^ a * (M_mu + 1 / 2) ≤
      (((7 : ℚ) / 6) ^ 16 + 1 / 2) * ((3 : ℚ) / 2) ^ 31 := by
    have h76 : ((7 : ℚ) / 6) ^ (c - 1 - a) ≤ ((7 : ℚ) / 6) ^ 15 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h32_c : ((3 : ℚ) / 2) ^ (c - 1) ≤ ((3 : ℚ) / 2) ^ 31 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h32_a : ((3 : ℚ) / 2) ^ a ≤ ((3 : ℚ) / 2) ^ 31 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul_pow : ((3 : ℚ) / 2) ^ a * ((3 : ℚ) / 2) ^ (c - 1 - a) = ((3 : ℚ) / 2) ^ (c - 1) := by
      rw [← pow_add, show a + (c - 1 - a) = c - 1 by omega]
    have hterm1 : ((3 : ℚ) / 2) ^ a * M_mu ≤ ((7 : ℚ) / 6) ^ 16 * ((3 : ℚ) / 2) ^ 31 := by
      have heq : ((3 : ℚ) / 2) ^ a * M_mu =
          ((7 : ℚ) / 6) * ((7 : ℚ) / 6) ^ (c - 1 - a) * ((3 : ℚ) / 2) ^ (c - 1) := by
        dsimp only [M_mu]; rw [← hmul_pow]; ring
      rw [heq]
      have h1 : ((7 : ℚ) / 6) * ((7 : ℚ) / 6) ^ (c - 1 - a) ≤ ((7 : ℚ) / 6) ^ 16 := by
        calc ((7 : ℚ) / 6) * ((7 : ℚ) / 6) ^ (c - 1 - a)
            ≤ ((7 : ℚ) / 6) * ((7 : ℚ) / 6) ^ 15 := mul_le_mul_of_nonneg_left h76 (by norm_num)
          _ = ((7 : ℚ) / 6) ^ 16 := by ring
      exact mul_le_mul h1 h32_c (by positivity) (by positivity)
    have hterm2 : ((3 : ℚ) / 2) ^ a * (1 / 2) ≤ (1 / 2) * ((3 : ℚ) / 2) ^ 31 := by linarith
    linarith
  refine ⟨M_mu, by dsimp only [M_mu]; positivity, ?_, ?_, ?_⟩
  · intro l hl
    have hlk : l < k := by omega
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast hg
    have hg_ge : (1 : ℚ) ≤ |(g : ℚ)| := by
      have : (1 : ℤ) ≤ |g| := Int.one_le_abs hg
      exact_mod_cast this
    have hbs_eq : bStar B' l hlk = bStar B0 l hlk :=
      bStar_eq_of_prefix_eq B0 B' (by omega) (fun r hr => funext (hpre r hr)) l hl
    have hgs_eq : gsSqQ B' l hlk = gsSqQ B0 l hlk := by
      unfold gsSqQ; rw [hbs_eq]
    have hgs_pos : 0 < gsSqQ B0 l hlk := gsSqQ_pos B0 hdet0 hlk
    have hdot : (g : ℚ) * gsDot (fun col => (B' ⟨a, hak⟩ col : ℚ)) (bStar B0 l hlk) =
        ∑ t ∈ Finset.Ico a c,
          if h : t < k then (x t : ℚ) * gsDot (fun col => (B0 ⟨t, h⟩ col : ℚ)) (bStar B0 l hlk) else 0 := by
      unfold gsDot
      rw [Finset.mul_sum]
      have hterm : ∀ col : Fin k,
          (g : ℚ) * ((B' ⟨a, hak⟩ col : ℚ) * bStar B0 l hlk col) =
          ∑ t ∈ Finset.Ico a c,
            (if h : t < k then (x t : ℚ) * ((B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col) else 0) := by
        intro col
        have hrc : ((g * B' ⟨a, hak⟩ col : ℤ) : ℚ) =
            ∑ t ∈ Finset.Ico a c, if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0 := by
          have := congrArg (Int.cast : ℤ → ℚ) (hrow_a col)
          simpa only [Int.cast_mul, Int.cast_sum, apply_dite (Int.cast : ℤ → ℚ), Int.cast_zero] using this
        calc (g : ℚ) * ((B' ⟨a, hak⟩ col : ℚ) * bStar B0 l hlk col)
            = ((g * B' ⟨a, hak⟩ col : ℤ) : ℚ) * bStar B0 l hlk col := by push_cast; ring
          _ = (∑ t ∈ Finset.Ico a c, if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0) *
                bStar B0 l hlk col := by rw [hrc]
          _ = ∑ t ∈ Finset.Ico a c,
                (if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0) * bStar B0 l hlk col :=
              Finset.sum_mul _ _ _
          _ = ∑ t ∈ Finset.Ico a c,
                if h : t < k then (x t : ℚ) * ((B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col) else 0 :=
              Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      calc ∑ col : Fin k, (g : ℚ) * ((B' ⟨a, hak⟩ col : ℚ) * bStar B0 l hlk col)
          = ∑ col : Fin k, ∑ t ∈ Finset.Ico a c,
              (if h : t < k then (x t : ℚ) * ((B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col) else 0) :=
            Finset.sum_congr rfl fun col _ => hterm col
        _ = ∑ t ∈ Finset.Ico a c, ∑ col : Fin k,
              (if h : t < k then (x t : ℚ) * ((B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col) else 0) :=
            Finset.sum_comm
        _ = ∑ t ∈ Finset.Ico a c,
              if h : t < k then (x t : ℚ) * ∑ col : Fin k, (B0 ⟨t, h⟩ col : ℚ) * bStar B0 l hlk col else 0 :=
            Finset.sum_congr rfl fun t _ => by split_ifs <;> [rw [← Finset.mul_sum]; simp]
    have hmu_eq : (g : ℚ) * gsMuQ B' a l hak hlk =
        ∑ t ∈ Finset.Ico a c, if h : t < k then (x t : ℚ) * gsMuQ B0 t l h hlk else 0 := by
      unfold gsMuQ
      rw [hbs_eq, ← mul_div_assoc, hdot, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> [ring; simp]
    have habs_g : |(g : ℚ)| * |gsMuQ B' a l hak hlk| ≤ Sx * (1 / 2) := by
      rw [← abs_mul, hmu_eq]
      calc |∑ t ∈ Finset.Ico a c, if h : t < k then (x t : ℚ) * gsMuQ B0 t l h hlk else 0|
          ≤ ∑ t ∈ Finset.Ico a c, |if h : t < k then (x t : ℚ) * gsMuQ B0 t l h hlk else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Ico a c, |(x t : ℚ)| * (1 / 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' := Finset.mem_Ico.mp ht
            have htk : t < k := by omega
            rw [dif_pos htk, abs_mul]
            have hmu_t : |gsMuQ B0 t l htk hlk| ≤ (1 : ℚ) / 2 := by
              have := hμ t l ht'.2 (by omega)
              rwa [muN, dif_pos ⟨htk, hlk⟩] at this
            exact mul_le_mul_of_nonneg_left hmu_t (abs_nonneg _)
        _ = Sx * (1 / 2) := (Finset.sum_mul _ _ _).symm
    have h1 : |gsMuQ B' a l hak hlk| ≤ |(g : ℚ)| * |gsMuQ B' a l hak hlk| :=
      le_mul_of_one_le_left (abs_nonneg _) hg_ge
    have h2 : Sx * (1 / 2) ≤ M_mu := by
      dsimp only [M_mu]; linarith
    exact (h1.trans habs_g).trans h2
  · exact hcomb.trans_lt (by norm_num)
  · have ha_le : (a : ℚ) ≤ 31 := by exact_mod_cast (by omega : a ≤ 31)
    have hsq : (((3 : ℚ) / 2) ^ a * (M_mu + 1 / 2)) ^ 2 ≤
        ((((7 : ℚ) / 6) ^ 16 + 1 / 2) * ((3 : ℚ) / 2) ^ 31) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [M_mu]; positivity) hcomb 2
    have hprod : (a : ℚ) * (((3 : ℚ) / 2) ^ a * (M_mu + 1 / 2)) ^ 2 ≤
        31 * ((((7 : ℚ) / 6) ^ 16 + 1 / 2) * ((3 : ℚ) / 2) ^ 31) ^ 2 :=
      mul_le_mul ha_le hsq (by positivity) (by norm_num)
    have hnum : (2 : ℚ) ^ 59 * (1 + 31 * ((((7 : ℚ) / 6) ^ 16 + 1 / 2) * ((3 : ℚ) / 2) ^ 31) ^ 2) ≤
        (2 : ℚ) ^ 122 := by norm_num
    linarith

/-- Lower bound on `gsSqQ B a` after any window-unimodular transform on `[a, c)` fixing rows `< a`:
there exists `t_max ∈ [a, c)` with `gsSqQ B0 t_max ≤ gsSqQ B a`; moreover, if `a ≥ 1`, `t_max < se`,
`se ≤ c`, `|gsMuQ B a (a - 1)| ≤ 1/2`, and row `a - 1` of `B0` is a shortest projected vector in
`[a - 1, se)`, then `gsSqQ B (a - 1) ≤ (50 / 37) * gsSqQ B a`. -/
theorem gsSqQ_ge_of_unimod_window {k a c : ℕ} {B0 B : Fin k → Fin k → ℤ}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hac : a < c) (hck : c ≤ k)
    (hunim : UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B)ᵀ a c) :
    ∃ (t_max : ℕ) (U : Matrix (Fin k) (Fin k) ℤ) (htm_a : a ≤ t_max) (htm_c : t_max < c),
      IsWindowUnimodular k a c U ∧ (Matrix.of B)ᵀ = (Matrix.of B0)ᵀ * U ∧
      U ⟨t_max, by omega⟩ ⟨a, by omega⟩ ≠ 0 ∧
      (∀ t (ht : t < k), t_max < t → U ⟨t, ht⟩ ⟨a, by omega⟩ = 0) ∧
      gsSqQ B0 t_max (by omega) ≤ gsSqQ B a (by omega) := by
  obtain ⟨U, hU, hBU⟩ := hunim
  have hak : a < k := by omega
  have hB_row : ∀ r : Fin k, ∀ col : Fin k, B r col = ∑ t : Fin k, U t r * B0 t col := by
    intro r col
    have h := congrFun (congrFun hBU col) r
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply] at h
    rw [h]; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hpre : ∀ r (hr : r < a), ∀ col : Fin k, B ⟨r, by omega⟩ col = B0 ⟨r, by omega⟩ col := by
    intro r hr col
    rw [hB_row ⟨r, by omega⟩ col, Finset.sum_eq_single ⟨r, by omega⟩]
    · rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) ⟨r, by omega⟩, if_pos rfl, one_mul]
    · intro t _ hne; rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow_a : ∀ col : Fin k, B ⟨a, hak⟩ col = ∑ t : Fin k, U t ⟨a, hak⟩ * B0 t col :=
    hB_row ⟨a, hak⟩
  have hzero_ge : ∀ t : Fin k, c ≤ t.val → U t ⟨a, hak⟩ = 0 :=
    fun t ht => hU.zero_below ⟨a, hak⟩ le_rfl hac t ht
  let S : Finset ℕ := (Finset.Ico a c).filter (fun t => ∃ h : t < k, U ⟨t, h⟩ ⟨a, hak⟩ ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero_ac : ∀ t : Fin k, a ≤ t.val → U t ⟨a, hak⟩ = 0 := by
      intro t hta
      by_cases htc : t.val < c
      · by_contra hnz
        have hmem : t.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hta, htc⟩, t.isLt, hnz⟩
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem
      · exact hzero_ge t (by omega)
    have hgs_pos : 0 < gsSqQ B a hak := gsSqQ_pos B hdet hak
    have hdot_eq : gsDot (fun col => (B ⟨a, hak⟩ col : ℚ)) (bStar B a hak) = gsSqQ B a hak :=
      gsDot_row_bStar_self B hdet hak
    have hdot0 : gsDot (fun col => (B ⟨a, hak⟩ col : ℚ)) (bStar B a hak) = 0 := by
      unfold gsDot
      have h1 : ∀ col : Fin k, (B ⟨a, hak⟩ col : ℚ) * bStar B a hak col =
          ∑ t : Fin k, (U t ⟨a, hak⟩ : ℚ) * ((B0 t col : ℚ) * bStar B a hak col) := by
        intro col
        rw [hrow_a col]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hta : t.val < a
      · rw [← Finset.mul_sum]
        have hbt : (fun col => (B0 t col : ℚ)) = (fun col => (B ⟨t.val, t.isLt⟩ col : ℚ)) :=
          funext fun col => congrArg (Int.cast : ℤ → ℚ) (hpre t.val hta col).symm
        have horth : ∑ col : Fin k, (B0 t col : ℚ) * bStar B a hak col = 0 := by
          change gsDot (fun col => (B0 t col : ℚ)) (bStar B a hak) = 0
          rw [hbt]; exact gsDot_row_bStar_eq_zero_of_lt B hdet t.isLt hak hta
        rw [horth, mul_zero]
      · rw [hzero_ac t (by omega)]; simp
    linarith
  let t_max := S.max' hS_ne
  have htm_mem : t_max ∈ S := Finset.max'_mem S hS_ne
  have htm_ico := (Finset.mem_filter.mp htm_mem).1
  obtain ⟨htm_k, htm_nz⟩ := (Finset.mem_filter.mp htm_mem).2
  have htm_a : a ≤ t_max := (Finset.mem_Ico.mp htm_ico).1
  have htm_c : t_max < c := (Finset.mem_Ico.mp htm_ico).2
  have hzero_gt : ∀ t (ht : t < k), t_max < t → U ⟨t, ht⟩ ⟨a, hak⟩ = 0 := by
    intro t ht hgt
    by_cases htc : t < c
    · by_contra hnz
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, htc⟩, ht, hnz⟩
      have hle := Finset.le_max' S t hmem
      omega
    · exact hzero_ge ⟨t, ht⟩ (by dsimp only; omega)
  -- `gsDot (bStar B a) (bStar B0 t_max) = U t_max a * gsSqQ B0 t_max`
  have hdot_bs : gsDot (bStar B a hak) (bStar B0 t_max htm_k) =
      (U ⟨t_max, htm_k⟩ ⟨a, hak⟩ : ℚ) * gsSqQ B0 t_max htm_k := by
    have hBa_bs : gsDot (bStar B a hak) (bStar B0 t_max htm_k) =
        gsDot (fun col => (B ⟨a, hak⟩ col : ℚ)) (bStar B0 t_max htm_k) := by
      have hsum0 : ∑ col : Fin k,
          (∑ l : Fin a, gsMuQ B a l.val hak (by omega) * bStar B l.val (by omega) col) *
            bStar B0 t_max htm_k col = 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h1 : ∑ col : Fin k, gsMuQ B a l.val hak (by omega) * bStar B l.val (by omega) col *
            bStar B0 t_max htm_k col =
            gsMuQ B a l.val hak (by omega) * gsDot (bStar B l.val (by omega)) (bStar B0 t_max htm_k) := by
          unfold gsDot; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun col _ => by ring
        rw [h1, bStar_eq_of_prefix_eq B0 B (by omega) (fun r hr => funext (hpre r hr)) l.val l.isLt,
            gsDot_comm, (bStar_props B0 hdet0 t_max htm_k).1 l.val (by omega), mul_zero]
      unfold gsDot
      have hexp : ∑ col : Fin k, (B ⟨a, hak⟩ col : ℚ) * bStar B0 t_max htm_k col =
          ∑ col : Fin k, bStar B a hak col * bStar B0 t_max htm_k col +
          ∑ col : Fin k, (∑ l : Fin a, gsMuQ B a l.val hak (by omega) * bStar B l.val (by omega) col) *
            bStar B0 t_max htm_k col := by
        simp_rw [row_eq_bStar_sum_Ico B hak, add_mul, Finset.sum_add_distrib]
      linarith
    rw [hBa_bs]
    unfold gsDot
    have h1 : ∀ col : Fin k, (B ⟨a, hak⟩ col : ℚ) * bStar B0 t_max htm_k col =
        ∑ t : Fin k, (U t ⟨a, hak⟩ : ℚ) * ((B0 t col : ℚ) * bStar B0 t_max htm_k col) := by
      intro col; rw [hrow_a col]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.sum_eq_single ⟨t_max, htm_k⟩]
    · rw [← Finset.mul_sum]
      exact congrArg _ (gsDot_row_bStar_self B0 hdet0 htm_k)
    · intro t _ hne
      by_cases hlt : t.val < t_max
      · rw [← Finset.mul_sum]
        have horth : ∑ col : Fin k, (B0 t col : ℚ) * bStar B0 t_max htm_k col = 0 :=
          gsDot_row_bStar_eq_zero_of_lt B0 hdet0 t.isLt htm_k hlt
        rw [horth, mul_zero]
      · have hgt : t_max < t.val := by
          have : t.val ≠ t_max := fun h => hne (Fin.ext h)
          omega
        rw [hzero_gt t.val t.isLt hgt]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcs := Gen.gsDot_sq_le (bStar B a hak) (bStar B0 t_max htm_k)
  rw [hdot_bs] at hcs
  have hgs_tm_pos : 0 < gsSqQ B0 t_max htm_k := gsSqQ_pos B0 hdet0 htm_k
  have hu_ge : (1 : ℚ) ≤ (U ⟨t_max, htm_k⟩ ⟨a, hak⟩ : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ |U ⟨t_max, htm_k⟩ ⟨a, hak⟩| := Int.one_le_abs htm_nz
    have h1 : (1 : ℚ) ≤ |(U ⟨t_max, htm_k⟩ ⟨a, hak⟩ : ℚ)| := by exact_mod_cast this
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2
    rwa [sq_abs, one_pow] at h2
  have hgs_le : gsSqQ B0 t_max htm_k ≤ gsSqQ B a hak := by
    have h1 : (gsSqQ B0 t_max htm_k) ^ 2 ≤ gsSqQ B a hak * gsSqQ B0 t_max htm_k := by
      have hsq : (U ⟨t_max, htm_k⟩ ⟨a, hak⟩ : ℚ) ^ 2 * (gsSqQ B0 t_max htm_k) ^ 2 ≤
          gsSqQ B a hak * gsSqQ B0 t_max htm_k := by
        simpa only [mul_pow, gsSqQ] using hcs
      have hge : (gsSqQ B0 t_max htm_k) ^ 2 ≤ (U ⟨t_max, htm_k⟩ ⟨a, hak⟩ : ℚ) ^ 2 * (gsSqQ B0 t_max htm_k) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hu_ge
      linarith
    nlinarith
  exact ⟨t_max, U, htm_a, htm_c, hU, hBU, htm_nz, hzero_gt, hgs_le⟩

/-! ### 6B. Basis-Dependent `W(j)` Certificate (`aeps_hwin_of_M`) and `SvpMinAt` Bridge -/

/-- Per-`imax` row-0 gap cap (`hq_cap`) for `dim-32` (`M_gs = 2^53`, `M_row = 9 * 2^53`). -/
def capQPrimal (imax : ℕ) : ℕ :=
  match imax with
  | 1 => 154 | 2 => 150 | 3 => 147 | 4 => 143 | 5 => 139 | 6 => 135 | 7 => 132 | 8 => 128
  | 9 => 124 | 10 => 121 | 11 => 117 | 12 => 113 | 13 => 109 | 14 => 106 | 15 => 102 | 16 => 98
  | 17 => 94 | 18 => 91 | 19 => 87 | 20 => 83 | 21 => 80 | 22 => 76 | 23 => 72 | 24 => 68
  | 25 => 65 | 26 => 61 | 27 => 57 | 28 => 53 | 29 => 50 | 30 => 46 | 31 => 42
  | _ => 0

/-- Per-`imax` pairwise gap cap (`hrow_cap`) for `dim-32` (`M_gs = 2^53`, `M_row = 9 * 2^53`). -/
def capRowPrimal (imax : ℕ) : ℕ :=
  match imax with
  | 1 => 156 | 2 => 153 | 3 => 149 | 4 => 145 | 5 => 142 | 6 => 138 | 7 => 134 | 8 => 130
  | 9 => 127 | 10 => 123 | 11 => 119 | 12 => 115 | 13 => 112 | 14 => 108 | 15 => 104 | 16 => 101
  | 17 => 97 | 18 => 93 | 19 => 89 | 20 => 86 | 21 => 82 | 22 => 78 | 23 => 74 | 24 => 71
  | 25 => 67 | 26 => 63 | 27 => 60 | 28 => 56 | 29 => 52 | 30 => 48 | 31 => 45
  | _ => 0

private theorem tight_partial_geom_le (j : ℕ) :
    (((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37) ≤
      ((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have hrec : (((50 : ℚ) / 37) ^ (j + 2) - 1) / ((13 : ℚ) / 37) =
        ((50 : ℚ) / 37) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) + 1 := by
      rw [pow_succ']; ring
    calc (((50 : ℚ) / 37) ^ (j + 2) - 1) / ((13 : ℚ) / 37)
        = ((50 : ℚ) / 37) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) + 1 := hrec
      _ ≤ ((50 : ℚ) / 37) * (((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j) +
            (((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j) := by linarith
      _ ≤ (((50 : ℚ) / 37) * ((291 : ℚ) / 128)) *
            (((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j) := by linarith
      _ = ((50 : ℚ) / 37) ^ (j + 1) * ((291 : ℚ) / 128) ^ (j + 1) := by ring

/-- **Tight split-gap `SrRowWindowTightCert` (`BASIS-W` exact-rem split):**
separates row-0 gap `gap0` (controlling `C_lo` / `hq_cap`) from pairwise gap `gap`
(controlling `W_min` / `hrow_cap`) and uses the exact `(j+1)`-term prefix sum (maximized at `j = 0`). -/
theorem aeps_hwin_of_gap_tight {k i imax gap0 gap : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {M_gs M_row : ℚ} (hM_gs : 0 ≤ M_gs) (hM_row : 0 ≤ M_row)
    (hi_le : i ≤ imax) (hik : i < k) (himax_pos : 1 ≤ imax)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs)
    (hrow_i : rowSqQ B i hik ≤ M_row)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio0 : ∀ j (hj0 : 0 < j) (hji : j < i),
      gsSqQ B 0 (by omega) ≤ ((50 : ℚ) / 37) ^ (gap0 + j) * gsSqQ B j (by omega))
    (hratio : ∀ l j (hlj : l < j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (gap + (j - l)) * gsSqQ B j (by omega))
    (hq_cap : (33 : ℚ) / 32 * (((50 : ℚ) / 37) ^ (imax - 1 + gap0) *
        (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs))) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2)
    (hrow_cap : ((50 : ℚ) / 37) ^ (imax - 1 + gap) *
        (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs)) + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) :
    SrRowCert B i hik := by
  right; right; left
  have hY_ge : (1 : ℚ) ≤ (291 : ℚ) / 128 := by norm_num
  have hA_ge : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  let gB : ℕ → ℚ := fun r =>
    if hr : r < k then ((50 : ℚ) / 37) ^ r * gsSqQ B r hr else 1
  have hgB_pos : ∀ r, r < i → 0 < gB r := fun r hri => by
    have hrk : r < k := by omega
    dsimp only [gB]; rw [dif_pos hrk]
    exact mul_pos (by positivity) (gsSqQ_pos B hdet hrk)
  have hgB_ratio : ∀ l r, l ≤ r → r < i → gB l ≤ ((50 : ℚ) / 37) ^ gap * gB r := by
    intro l r hlr hri
    have hlk : l < k := by omega
    have hrk : r < k := by omega
    dsimp only [gB]; rw [dif_pos hlk, dif_pos hrk]
    by_cases heq : l = r
    · subst heq
      have h1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap := one_le_pow₀ hA_ge
      have hnn : 0 ≤ ((50 : ℚ) / 37) ^ l * gsSqQ B l hlk :=
        mul_nonneg (by positivity) (gsSqQ_pos B hdet hlk).le
      nlinarith
    · have hlt : l < r := by omega
      have hr1 := hratio l r hlt hri
      have hmul := mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ l)
      have hpow : ((50 : ℚ) / 37) ^ l * ((50 : ℚ) / 37) ^ (gap + (r - l)) =
          ((50 : ℚ) / 37) ^ gap * ((50 : ℚ) / 37) ^ r := by
        rw [← pow_add, ← pow_add, show l + (gap + (r - l)) = gap + r by omega]
      calc ((50 : ℚ) / 37) ^ l * gsSqQ B l hlk
          ≤ ((50 : ℚ) / 37) ^ l * (((50 : ℚ) / 37) ^ (gap + (r - l)) * gsSqQ B r hrk) := hmul
        _ = ((50 : ℚ) / 37) ^ gap * (((50 : ℚ) / 37) ^ r * gsSqQ B r hrk) := by rw [← mul_assoc, hpow]; ring
  have hgB0_ratio : ∀ r, r < i → (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap0 * gB r := by
    intro r hri
    have hrk : r < k := by omega
    dsimp only [gB]; rw [dif_pos hrk]
    by_cases hr0 : r = 0
    · subst hr0; rw [pow_zero, one_mul]
      have h1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap0 := one_le_pow₀ hA_ge
      nlinarith
    · have hpos : 0 < r := by omega
      have h1 := hratio0 r hpos hri
      rw [pow_add] at h1
      calc (1 : ℚ) ≤ gsSqQ B 0 (by omega) := hgs0
        _ ≤ ((50 : ℚ) / 37) ^ gap0 * ((50 : ℚ) / 37) ^ r * gsSqQ B r hrk := h1
        _ = ((50 : ℚ) / 37) ^ gap0 * (((50 : ℚ) / 37) ^ r * gsSqQ B r hrk) := by ring
  let mB : ∀ j, j < i → ℚ := fun j hji =>
    (Finset.Ico j i).inf' ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, hji⟩⟩ gB
  let W_min : ℚ := ((37 : ℚ) / 50) ^ gap
  let W : ℕ → ℚ := fun j => if h : j < i then mB j h / gB j else 1
  let C_lo : ℕ → ℚ := fun j => ((50 : ℚ) / 37) ^ (j + gap0)
  have hW_min_pos : 0 < W_min := by dsimp only [W_min]; positivity
  have hcancel : ((50 : ℚ) / 37) ^ gap * W_min = 1 := by
    dsimp only [W_min]; rw [← mul_pow]; norm_num
  have hinv_W_min : 1 / W_min = ((50 : ℚ) / 37) ^ gap := by
    rw [div_eq_iff hW_min_pos.ne', hcancel]
  have hmB_lo : ∀ j (hji : j < i), W_min * gB j ≤ mB j hji := fun j hji => by
    dsimp only [mB]
    refine Finset.le_inf' _ _ fun r hr => ?_
    have hjr : j ≤ r := (Finset.mem_Ico.mp hr).1
    have hri : r < i := (Finset.mem_Ico.mp hr).2
    have h1 := hgB_ratio j r hjr hri
    have h2 := mul_le_mul_of_nonneg_left h1 hW_min_pos.le
    calc W_min * gB j ≤ W_min * (((50 : ℚ) / 37) ^ gap * gB r) := h2
      _ = (((50 : ℚ) / 37) ^ gap * W_min) * gB r := by ring
      _ = gB r := by rw [hcancel, one_mul]
  have hmB_hi : ∀ j (hji : j < i), mB j hji ≤ gB j := fun j hji =>
    Finset.inf'_le gB (Finset.mem_Ico.mpr ⟨le_rfl, hji⟩)
  have hmB_mono : ∀ l j (hlj : l ≤ j) (hji : j < i), mB l (by omega) ≤ mB j hji := by
    intro l j hlj hji
    dsimp only [mB]
    refine Finset.le_inf' _ _ fun r hr => ?_
    exact Finset.inf'_le gB (Finset.mem_Ico.mpr ⟨hlj.trans (Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2⟩)
  refine ⟨W_min, M_gs, M_row, C_lo, W, aepsDGen i M_gs M_row,
    fun _ _ => by dsimp only [C_lo]; positivity, hW_min_pos, hM_gs,
    fun l hli => by
      dsimp only [W]; rw [dif_pos hli]
      exact (le_div_iff₀ (hgB_pos l hli)).mpr (hmB_lo l hli),
    fun l hli => by
      dsimp only [W]; rw [dif_pos hli]
      exact (div_le_one (hgB_pos l hli)).mpr (hmB_hi l hli),
    hgs, by rw [aepsDGen_self], hrow_i, ?_, ?_, ?_⟩
  · intro j hji
    refine ⟨aepsDGen_nonneg hM_gs hM_row, aepsDGen_step hM_gs hji, ?_, ?_⟩
    · have hDj1 := aepsDGen_le_geom (i := i) (M_gs := M_gs) (M_row := M_row) (j := j + 1) hM_gs hM_row
      have hY_le : ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤ ((291 : ℚ) / 128) ^ (imax - 1) :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hpow_eq : C_lo j * ((50 : ℚ) / 37) ^ (i - 1 - j) = ((50 : ℚ) / 37) ^ (i - 1 + gap0) := by
        dsimp only [C_lo]; rw [← pow_add, show j + gap0 + (i - 1 - j) = i - 1 + gap0 by omega]
      have hA_le : ((50 : ℚ) / 37) ^ (i - 1 + gap0) ≤ ((50 : ℚ) / 37) ^ (imax - 1 + gap0) :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hprod : ((50 : ℚ) / 37) ^ (i - 1 + gap0) * aepsDGen i M_gs M_row (j + 1) ≤
          ((50 : ℚ) / 37) ^ (imax - 1 + gap0) * (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs)) := by
        have h1 := hDj1.trans (mul_le_mul_of_nonneg_right hY_le (by linarith))
        exact mul_le_mul hA_le h1 (aepsDGen_nonneg hM_gs hM_row) (by positivity)
      rw [hpow_eq]; linarith
    · have hDj1 := aepsDGen_le_geom (i := i) (M_gs := M_gs) (M_row := M_row) (j := j + 1) hM_gs hM_row
      have hpg := tight_partial_geom_le j
      have hpg_nn : 0 ≤ (((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37) := by
        have : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (j + 1) := one_le_pow₀ hA_ge
        linarith
      have hsum_le : ((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) *
          ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤
          ((50 : ℚ) / 37) ^ (imax - 1) * ((291 : ℚ) / 128) ^ (imax - 1) := by
        have h1 := mul_le_mul_of_nonneg_left hpg (by positivity : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ (i - 1 - j))
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ ((291 : ℚ) / 128) ^ (i - (j + 1)))
        have hcomb : ((50 : ℚ) / 37) ^ (i - 1 - j) * (((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j) *
            ((291 : ℚ) / 128) ^ (i - (j + 1)) =
            ((50 : ℚ) / 37) ^ (i - 1) * ((291 : ℚ) / 128) ^ (i - 1) := by
          have hA : ((50 : ℚ) / 37) ^ (i - 1 - j) * ((50 : ℚ) / 37) ^ j = ((50 : ℚ) / 37) ^ (i - 1) := by
            rw [← pow_add, show i - 1 - j + j = i - 1 by omega]
          have hY : ((291 : ℚ) / 128) ^ j * ((291 : ℚ) / 128) ^ (i - (j + 1)) = ((291 : ℚ) / 128) ^ (i - 1) := by
            rw [← pow_add, show j + (i - (j + 1)) = i - 1 by omega]
          calc ((50 : ℚ) / 37) ^ (i - 1 - j) * (((50 : ℚ) / 37) ^ j * ((291 : ℚ) / 128) ^ j) *
                ((291 : ℚ) / 128) ^ (i - (j + 1))
              = (((50 : ℚ) / 37) ^ (i - 1 - j) * ((50 : ℚ) / 37) ^ j) *
                (((291 : ℚ) / 128) ^ j * ((291 : ℚ) / 128) ^ (i - (j + 1))) := by ring
            _ = ((50 : ℚ) / 37) ^ (i - 1) * ((291 : ℚ) / 128) ^ (i - 1) := by rw [hA, hY]
        have h3 : ((50 : ℚ) / 37) ^ (i - 1) * ((291 : ℚ) / 128) ^ (i - 1) ≤
            ((50 : ℚ) / 37) ^ (imax - 1) * ((291 : ℚ) / 128) ^ (imax - 1) :=
          mul_le_mul (pow_le_pow_right₀ hA_ge (by omega)) (pow_le_pow_right₀ hY_ge (by omega))
            (by positivity) (by positivity)
        linarith
      rw [hinv_W_min]
      have hstep : ((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) *
          ((50 : ℚ) / 37) ^ gap * aepsDGen i M_gs M_row (j + 1) ≤
          ((50 : ℚ) / 37) ^ (imax - 1 + gap) * (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs)) := by
        have h1 : ((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) *
            ((50 : ℚ) / 37) ^ gap * aepsDGen i M_gs M_row (j + 1) ≤
            ((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) *
            ((50 : ℚ) / 37) ^ gap * (((291 : ℚ) / 128) ^ (i - (j + 1)) * (M_row + 5 * M_gs)) :=
          mul_le_mul_of_nonneg_left hDj1 (by positivity)
        have h2 : ((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) *
            ((50 : ℚ) / 37) ^ gap * (((291 : ℚ) / 128) ^ (i - (j + 1)) * (M_row + 5 * M_gs)) =
            (((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37)) *
              ((291 : ℚ) / 128) ^ (i - (j + 1))) * (((50 : ℚ) / 37) ^ gap * (M_row + 5 * M_gs)) := by ring
        have h3 := mul_le_mul_of_nonneg_right hsum_le (by positivity : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap * (M_row + 5 * M_gs))
        have h4 : ((50 : ℚ) / 37) ^ (imax - 1) * ((291 : ℚ) / 128) ^ (imax - 1) *
            (((50 : ℚ) / 37) ^ gap * (M_row + 5 * M_gs)) =
            ((50 : ℚ) / 37) ^ (imax - 1 + gap) * (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs)) := by
          rw [pow_add]; ring
        linarith
      linarith
  · intro j hji
    have hjk : j < k := by omega
    have hgj_pos := hgB_pos j hji
    have hgj_eq : gB j = ((50 : ℚ) / 37) ^ j * gsSqQ B j hjk := by
      dsimp only [gB]; rw [dif_pos hjk]
    have hprod_eq : C_lo j * (gsSqQ B j hjk * W j) = ((50 : ℚ) / 37) ^ gap0 * mB j hji := by
      dsimp only [C_lo, W]; rw [dif_pos hji, pow_add]
      have : ((50 : ℚ) / 37) ^ j * ((50 : ℚ) / 37) ^ gap0 * (gsSqQ B j hjk * (mB j hji / gB j)) =
          ((50 : ℚ) / 37) ^ gap0 * mB j hji * (gB j / gB j) := by rw [hgj_eq]; ring
      rw [this, div_self hgj_pos.ne', mul_one]
    rw [hprod_eq]
    have hcancel0 : ((50 : ℚ) / 37) ^ gap0 * ((37 : ℚ) / 50) ^ gap0 = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : ((37 : ℚ) / 50) ^ gap0 ≤ mB j hji := by
      have hm0 : ((37 : ℚ) / 50) ^ gap0 ≤ mB 0 (by omega) := by
        dsimp only [mB]
        refine Finset.le_inf' _ _ fun r hr => ?_
        have hri : r < i := (Finset.mem_Ico.mp hr).2
        have h2 := mul_le_mul_of_nonneg_left (hgB0_ratio r hri) (by positivity : (0 : ℚ) ≤ ((37 : ℚ) / 50) ^ gap0)
        calc ((37 : ℚ) / 50) ^ gap0 = ((37 : ℚ) / 50) ^ gap0 * 1 := (mul_one _).symm
          _ ≤ ((37 : ℚ) / 50) ^ gap0 * (((50 : ℚ) / 37) ^ gap0 * gB r) := h2
          _ = (((50 : ℚ) / 37) ^ gap0 * ((37 : ℚ) / 50) ^ gap0) * gB r := by ring
          _ = gB r := by rw [hcancel0, one_mul]
      exact hm0.trans (hmB_mono 0 j (Nat.zero_le j) hji)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap0)
    rwa [hcancel0] at h2
  · intro j hji l hlj
    have hlk : l < k := by omega
    have hjk : j < k := by omega
    have hgl_pos := hgB_pos l (by omega)
    have hgj_pos := hgB_pos j hji
    have hgl_eq : gB l = ((50 : ℚ) / 37) ^ l * gsSqQ B l hlk := by dsimp only [gB]; rw [dif_pos hlk]
    have hgj_eq : gB j = ((50 : ℚ) / 37) ^ j * gsSqQ B j hjk := by dsimp only [gB]; rw [dif_pos hjk]
    have hAp : (0 : ℚ) < ((50 : ℚ) / 37) ^ l := by positivity
    have hlhs : ((50 : ℚ) / 37) ^ l * (gsSqQ B l hlk * W l) = mB l (by omega) := by
      dsimp only [W]; rw [dif_pos (by omega : l < i)]
      have : ((50 : ℚ) / 37) ^ l * (gsSqQ B l hlk * (mB l (by omega) / gB l)) =
          mB l (by omega) * (gB l / gB l) := by rw [hgl_eq]; ring
      rw [this, div_self hgl_pos.ne', mul_one]
    have hrhs : ((50 : ℚ) / 37) ^ l * (((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j hjk * W j)) = mB j hji := by
      dsimp only [W]; rw [dif_pos hji]
      have hpow : ((50 : ℚ) / 37) ^ l * ((50 : ℚ) / 37) ^ (j - l) = ((50 : ℚ) / 37) ^ j := by
        rw [← pow_add, show l + (j - l) = j by omega]
      have : ((50 : ℚ) / 37) ^ l * (((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j hjk * (mB j hji / gB j))) =
          mB j hji * (gB j / gB j) := by rw [← mul_assoc, hpow, hgj_eq]; ring
      rw [this, div_self hgj_pos.ne', mul_one]
    have hle := hmB_mono l j hlj.le hji
    rw [← hlhs, ← hrhs] at hle
    exact le_of_mul_le_mul_left hle hAp

/-- Primal-only instantiation of `aeps_hwin_of_gap_tight` (`M_gs = 2^53`, `M_row = 9 * 2^53`,
`gap0 ≤ capQPrimal imax`, `gap ≤ capRowPrimal imax`). -/
theorem aeps_hwin_of_capPrimal {k i imax gap0 gap : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    (hi_le : i ≤ imax) (hik : i < k) (himax_pos : 1 ≤ imax) (himax_le : imax ≤ 31)
    (hgap0 : gap0 ≤ capQPrimal imax) (hgap : gap ≤ capRowPrimal imax)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 53)
    (hrow_i : rowSqQ B i hik ≤ 9 * (2 : ℚ) ^ 53)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio0 : ∀ j (hj0 : 0 < j) (hji : j < i),
      gsSqQ B 0 (by omega) ≤ ((50 : ℚ) / 37) ^ (gap0 + j) * gsSqQ B j (by omega))
    (hratio : ∀ l j (hlj : l < j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (gap + (j - l)) * gsSqQ B j (by omega)) :
    SrRowCert B i hik := by
  have hratio0' : ∀ j (hj0 : 0 < j) (hji : j < i),
      gsSqQ B 0 (by omega) ≤ ((50 : ℚ) / 37) ^ (capQPrimal imax + j) * gsSqQ B j (by omega) := by
    intro j hj0 hji
    have h1 := hratio0 j hj0 hji
    have hpow : ((50 : ℚ) / 37) ^ (gap0 + j) ≤ ((50 : ℚ) / 37) ^ (capQPrimal imax + j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (gsSqQ_pos B hdet (by omega)).le)
  have hratio' : ∀ l j (hlj : l < j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (capRowPrimal imax + (j - l)) * gsSqQ B j (by omega) := by
    intro l j hlj hji
    have h1 := hratio l j hlj hji
    have hpow : ((50 : ℚ) / 37) ^ (gap + (j - l)) ≤ ((50 : ℚ) / 37) ^ (capRowPrimal imax + (j - l)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (gsSqQ_pos B hdet (by omega)).le)
  refine aeps_hwin_of_gap_tight (imax := imax) (gap0 := capQPrimal imax) (gap := capRowPrimal imax)
    (M_gs := (2 : ℚ) ^ 53) (M_row := 9 * (2 : ℚ) ^ 53)
    B hdet (by norm_num) (by norm_num) hi_le hik himax_pos hgs hrow_i hgs0 hratio0' hratio' ?_ ?_
  · dsimp only [capQPrimal]; interval_cases imax <;> norm_num
  · dsimp only [capRowPrimal]; interval_cases imax <;> norm_num

/-- `a = 0` Lovász `SrRowCert` (`gap0 = gap = 0`, `M_gs = 2^53`, `M_row = 9 * 2^53`, `i ≤ 31`). -/
theorem aeps_hwin_a0_primal {k i : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    (hi31 : i ≤ 31) (hik : i < k)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 53)
    (hrow_i : rowSqQ B i hik ≤ 9 * (2 : ℚ) ^ 53)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hlov : ∀ l j (hlj : l < j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    SrRowCert B i hik :=
  aeps_hwin_of_gap_tight (imax := 31) (gap0 := 0) (gap := 0)
    (M_gs := (2 : ℚ) ^ 53) (M_row := 9 * (2 : ℚ) ^ 53)
    B hdet (by norm_num) (by norm_num) hi31 hik (by decide) hgs hrow_i hgs0
    (fun j hj0 hji => by simpa only [zero_add, Nat.sub_zero] using hlov 0 j hj0 hji)
    (fun l j hlj hji => by simpa only [zero_add] using hlov l j hlj hji)
    (by norm_num) (by norm_num)

/-- Orthogonal projection of `w` onto `span(B[0..a))⊥`. -/
noncomputable def projPerp {k : ℕ} (B : Fin k → Fin k → ℤ) (a : ℕ) (ha : a ≤ k)
    (w : Fin k → ℚ) : Fin k → ℚ :=
  fun col => w col - ∑ l : Fin a,
    (gsDot w (bStar B l.val (by omega)) / gsSqQ B l.val (by omega)) * bStar B l.val (by omega) col

/-- `primalSqNormQ B a c y` equals `gsDot (projPerp B a w) (projPerp B a w)` where
`w = ∑_{t ∈ [a, c)} y t • B t`. -/
theorem primalSqNormQ_eq_projPerp_sq {k a c : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hac : a ≤ c) (hck : c ≤ k) (y : ℕ → ℤ) :
    let w : Fin k → ℚ := fun col =>
      ∑ t ∈ Finset.Ico a c, if h : t < k then (y t : ℚ) * (B ⟨t, h⟩ col : ℚ) else 0
    primalSqNormQ B a c y = gsDot (projPerp B a (by omega) w) (projPerp B a (by omega) w) := by
  intro w
  -- Express `w col` in the orthogonal `bStar` basis:
  have hw_expand : ∀ col : Fin k, w col =
      ∑ j ∈ Finset.range c,
        (∑ t ∈ Finset.Ico (max a j) c, uN B j t * (y t : ℚ)) *
          (if hj : j < k then bStar B j hj col else 0) := by
    intro col
    dsimp only [w]
    have hrow_uN : ∀ t (ht : t < k), (B ⟨t, ht⟩ col : ℚ) =
        ∑ j ∈ Finset.range (t + 1), uN B j t * (if hj : j < k then bStar B j hj col else 0) := by
      intro t ht
      rw [Finset.sum_range_succ, uN, if_neg (lt_irrefl t), if_pos rfl, one_mul, dif_pos ht,
          row_eq_bStar_sum_Ico B ht col, add_comm]
      congr 1
      rw [sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j < t := Finset.mem_range.mp hj
      have hjk : j < k := by omega
      simp only [uN, muN, hjt, ht, hjk, if_pos, dif_pos, and_self, ↓reduceDIte]
    have h1 : ∑ t ∈ Finset.Ico a c, (if h : t < k then (y t : ℚ) * (B ⟨t, h⟩ col : ℚ) else 0) =
        ∑ t ∈ Finset.Ico a c, ∑ j ∈ Finset.range c,
          if j ≤ t then (y t : ℚ) * (uN B j t * (if hj : j < k then bStar B j hj col else 0)) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htc : t < c := (Finset.mem_Ico.mp ht).2
      have htk : t < k := by omega
      rw [dif_pos htk, hrow_uN t htk, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range c).filter (fun j => j ≤ t) = Finset.range (t + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hfilt : (Finset.Ico a c).filter (fun t => j ≤ t) = Finset.Ico (max a j) c := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun t _ => by ring
  -- Inner product of `w` with `bStar B l` (`l < a`):
  have hdot_w : ∀ l (hla : l < a),
      gsDot w (bStar B l (by omega)) =
        (∑ t ∈ Finset.Ico (max a l) c, uN B l t * (y t : ℚ)) * gsSqQ B l (by omega) := by
    intro l hla
    have hlk : l < k := by omega
    unfold gsDot
    simp_rw [hw_expand, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single l]
    · simp_rw [dif_pos hlk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold gsSqQ; unfold gsDot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    · intro j hj hjl
      have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) hck
      simp_rw [dif_pos hjk]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have horth : gsDot (bStar B j hjk) (bStar B l hlk) = 0 := by
        rcases lt_or_gt_of_ne hjl with hlt | hgt
        · rw [gsDot_comm]; exact (bStar_props B hdet l hlk).1 j hlt
        · exact (bStar_props B hdet j hjk).1 l hgt
      have hfac : ∑ col : Fin k, uN B j i * (y i : ℚ) * bStar B j hjk col * bStar B l hlk col =
          uN B j i * (y i : ℚ) * gsDot (bStar B j hjk) (bStar B l hlk) := by
        unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      rw [hfac, horth, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- Therefore `projPerp B a w` equals the `[a, c)` part of the `bStar` expansion:
  have hperp_eq : ∀ col : Fin k, projPerp B a (by omega) w col =
      ∑ j ∈ Finset.Ico a c,
        primalCoord B c y j * (if hj : j < k then bStar B j hj col else 0) := by
    intro col
    unfold projPerp
    rw [hw_expand col]
    have hsplit : Finset.range c = Finset.range a ∪ Finset.Ico a c := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a c) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo_eq : ∑ l : Fin a,
          (gsDot w (bStar B l.val (by omega)) / gsSqQ B l.val (by omega)) * bStar B l.val (by omega) col =
        ∑ j ∈ Finset.range a,
          (∑ t ∈ Finset.Ico (max a j) c, uN B j t * (y t : ℚ)) *
            (if hj : j < k then bStar B j hj col else 0) := by
      rw [sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j < a := Finset.mem_range.mp hj
      have hjk : j < k := by omega
      rw [dif_pos hja, dif_pos hjk, hdot_w j hja,
          mul_div_cancel_right₀ _ (gsSqQ_pos B hdet hjk).ne']
    rw [hlo_eq, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : a ≤ j := (Finset.mem_Ico.mp hj).1
    rw [Nat.max_eq_right hja]; rfl
  -- Now take `gsDot (projPerp B a w) (projPerp B a w)` using orthogonality of `bStar`:
  unfold gsDot primalSqNormQ
  simp_rw [hperp_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hck
  have hinner : ∑ col : Fin k, primalCoord B c y j * (if hj' : j < k then bStar B j hj' col else 0) *
      ∑ l ∈ Finset.Ico a c, primalCoord B c y l * (if hl' : l < k then bStar B l hl' col else 0) =
      gsSqN B j * primalCoord B c y j ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp_rw [dif_pos hjk]; rw [← gsSqQ_eq_gsSqN B hjk]
      have : ∑ col : Fin k, primalCoord B c y j * bStar B j hjk col *
            (primalCoord B c y j * bStar B j hjk col) =
          primalCoord B c y j ^ 2 * gsSqQ B j hjk := by
        unfold gsSqQ gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [this, mul_comm]
    · intro l hl hlj
      have hlk : l < k := lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 hck
      simp_rw [dif_pos hjk, dif_pos hlk]
      have hfac : ∑ col : Fin k, primalCoord B c y j * bStar B j hjk col *
            (primalCoord B c y l * bStar B l hlk col) =
          primalCoord B c y j * primalCoord B c y l * gsDot (bStar B j hjk) (bStar B l hlk) := by
        unfold gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [hfac]
      have horth : gsDot (bStar B j hjk) (bStar B l hlk) = 0 := by
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · exact (bStar_props B hdet j hjk).1 l hlt
        · rw [gsDot_comm]; exact (bStar_props B hdet l hlk).1 j hgt
      rw [horth, mul_zero]
    · intro h; exact absurd hj h
  exact hinner.symm

/-- Semantic SVP-minimality invariant at row `p` over window `[p, se)`: row `p` achieves
the shortest nonzero projected norm in `π_p(L(B[p..se)))`. -/
def SvpMinAt {k : ℕ} (B : Fin k → Fin k → ℤ) (p se : ℕ) : Prop :=
  ∀ (hp : p < k) (hse : se ≤ k),
    ∀ y : ℕ → ℤ, (∃ t ∈ Finset.Ico p se, y t ≠ 0) →
      gsSqQ B p hp ≤ primalSqNormQ B p se y

/-- `projPerp B p` kills any row `B s` with `s < p`. -/
theorem projPerp_row_eq_zero {k p s : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hsp : s < p) (hpk : p ≤ k) :
    projPerp B p hpk (fun col => (B ⟨s, by omega⟩ col : ℚ)) = 0 := by
  have hsk : s < k := by omega
  funext col
  unfold projPerp
  simp only [Pi.zero_apply]
  have hdot_Bs : ∀ l (hlp : l < p),
      gsDot (fun c => (B ⟨s, hsk⟩ c : ℚ)) (bStar B l (by omega)) =
        (if l < s then gsMuQ B s l hsk (by omega) else if l = s then 1 else 0) * gsSqQ B l (by omega) := by
    intro l hlp
    have hlk : l < k := by omega
    unfold gsDot
    simp_rw [row_eq_bStar_sum_Ico B hsk, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ c : Fin k, bStar B s hsk c * bStar B l hlk c =
        (if l = s then 1 else 0) * gsSqQ B l hlk := by
      change gsDot (bStar B s hsk) (bStar B l hlk) = _
      by_cases hls : l = s
      · subst hls; simp [gsSqQ]
      · rw [if_neg hls, zero_mul]
        rcases lt_or_gt_of_ne hls with hlt | hgt
        · exact (bStar_props B hdet s hsk).1 l hlt
        · rw [gsDot_comm]; exact (bStar_props B hdet l hlk).1 s hgt
    have h2 : ∑ c : Fin k, (∑ r : Fin s, gsMuQ B s r.val hsk (by omega) * bStar B r.val (by omega) c) *
          bStar B l hlk c =
        (if l < s then gsMuQ B s l hsk (by omega) else 0) * gsSqQ B l hlk := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      by_cases hlt : l < s
      · rw [if_pos hlt, Finset.sum_eq_single ⟨l, hlt⟩]
        · have : ∑ c : Fin k, gsMuQ B s l hsk (by omega) * bStar B l hlk c * bStar B l hlk c =
              gsMuQ B s l hsk (by omega) * gsSqQ B l hlk := by
            unfold gsSqQ gsDot; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          exact this
        · intro r _ hne
          have hfac : ∑ c : Fin k, gsMuQ B s r.val hsk (by omega) * bStar B r.val (by omega) c * bStar B l hlk c =
              gsMuQ B s r.val hsk (by omega) * gsDot (bStar B r.val (by omega)) (bStar B l hlk) := by
            unfold gsDot; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          rw [hfac]
          have hrne : r.val ≠ l := fun h => hne (Fin.ext h)
          have horth : gsDot (bStar B r.val (by omega)) (bStar B l hlk) = 0 := by
            rcases lt_or_gt_of_ne hrne with h1' | h2'
            · rw [gsDot_comm]; exact (bStar_props B hdet l hlk).1 r.val h1'
            · exact (bStar_props B hdet r.val (by omega)).1 l h2'
          rw [horth, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hlt, zero_mul]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hfac : ∑ c : Fin k, gsMuQ B s r.val hsk (by omega) * bStar B r.val (by omega) c * bStar B l hlk c =
            gsMuQ B s r.val hsk (by omega) * gsDot (bStar B r.val (by omega)) (bStar B l hlk) := by
          unfold gsDot; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, gsDot_comm, (bStar_props B hdet l hlk).1 r.val (by omega), mul_zero]
    rw [h1, h2]
    split_ifs <;> first | omega | ring
  have hsum : ∑ l : Fin p,
        (gsDot (fun c => (B ⟨s, hsk⟩ c : ℚ)) (bStar B l.val (by omega)) / gsSqQ B l.val (by omega)) *
          bStar B l.val (by omega) col =
      (B ⟨s, hsk⟩ col : ℚ) := by
    have hsimp : ∀ l : Fin p,
        (gsDot (fun c => (B ⟨s, hsk⟩ c : ℚ)) (bStar B l.val (by omega)) / gsSqQ B l.val (by omega)) *
          bStar B l.val (by omega) col =
        (if l.val < s then gsMuQ B s l.val hsk (by omega) else if l.val = s then 1 else 0) *
          bStar B l.val (by omega) col := fun l => by
      rw [hdot_Bs l.val l.isLt, mul_div_cancel_right₀ _ (gsSqQ_pos B hdet (by omega)).ne']
    simp_rw [hsimp]
    rw [sum_fin_eq_sum_range]
    rw [← Finset.sum_subset (show Finset.range (s + 1) ⊆ Finset.range p by
      intro l hl; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega))]
    · rw [Finset.sum_range_succ, dif_pos hsp, if_neg (lt_irrefl s), if_pos rfl, one_mul,
          row_eq_bStar_sum_Ico B hsk col, add_comm]
      congr 1
      rw [sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hls : l < s := Finset.mem_range.mp hl
      simp only [dif_pos (by omega : l < p), dif_pos hls, if_pos hls]
    · intro l hl hnot
      have hlp : l < p := Finset.mem_range.mp hl
      have hge : s < l := by
        by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
      rw [dif_pos hlp, if_neg (by omega : ¬l < s), if_neg (by omega : l ≠ s), zero_mul]
  rw [hsum, sub_self]

/-- `projPerp B p` is unchanged when adding any linear combination of rows `B[0..p)`. -/
theorem projPerp_add_prefix {k p : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hpk : p ≤ k)
    (c : Fin p → ℚ) (w : Fin k → ℚ) :
    projPerp B p hpk (fun col => (∑ s : Fin p, c s * (B ⟨s.val, by omega⟩ col : ℚ)) + w col) =
      projPerp B p hpk w := by
  funext col
  have hlin : ∀ u v : Fin k → ℚ, projPerp B p hpk (fun x => u x + v x) col =
      projPerp B p hpk u col + projPerp B p hpk v col := by
    intro u v; unfold projPerp gsDot
    have hsum : ∑ l : Fin p,
          ((∑ x : Fin k, (u x + v x) * bStar B l.val (by omega) x) / gsSqQ B l.val (by omega)) *
            bStar B l.val (by omega) col =
        (∑ l : Fin p, ((∑ x : Fin k, u x * bStar B l.val (by omega) x) / gsSqQ B l.val (by omega)) *
            bStar B l.val (by omega) col) +
        (∑ l : Fin p, ((∑ x : Fin k, v x * bStar B l.val (by omega) x) / gsSqQ B l.val (by omega)) *
            bStar B l.val (by omega) col) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hadd : ∑ x : Fin k, (u x + v x) * bStar B l.val (by omega) x =
          (∑ x : Fin k, u x * bStar B l.val (by omega) x) +
          (∑ x : Fin k, v x * bStar B l.val (by omega) x) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hadd, add_div, add_mul]
    rw [hsum]; ring
  rw [hlin]
  have hpre0 : projPerp B p hpk (fun x => ∑ s : Fin p, c s * (B ⟨s.val, by omega⟩ x : ℚ)) col = 0 := by
    have hdot0 : ∀ l : Fin p,
        gsDot (fun x => ∑ s : Fin p, c s * (B ⟨s.val, by omega⟩ x : ℚ)) (bStar B l.val (by omega)) =
        ∑ s : Fin p, c s * gsDot (fun x => (B ⟨s.val, by omega⟩ x : ℚ)) (bStar B l.val (by omega)) := by
      intro l; unfold gsDot
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    unfold projPerp
    simp_rw [hdot0, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hz := congrFun (projPerp_row_eq_zero B hdet s.isLt hpk) col
    unfold projPerp at hz; simp only [Pi.zero_apply] at hz
    have hfac : ∑ l : Fin p,
          c s * gsDot (fun x => (B ⟨s.val, by omega⟩ x : ℚ)) (bStar B l.val (by omega)) /
            gsSqQ B l.val (by omega) * bStar B l.val (by omega) col =
        c s * ∑ l : Fin p,
          gsDot (fun x => (B ⟨s.val, by omega⟩ x : ℚ)) (bStar B l.val (by omega)) /
            gsSqQ B l.val (by omega) * bStar B l.val (by omega) col := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hfac, ← mul_sub, hz, mul_zero]
  rw [hpre0, zero_add]

/-- `projPerp B' p = projPerp B p` whenever `B'` and `B` agree on rows `< p`. -/
theorem projPerp_eq_of_prefix_eq {k p : ℕ} (B B' : Fin k → Fin k → ℤ)
    (hpk : p ≤ k) (hpre : ∀ r (hr : r < p), B' ⟨r, by omega⟩ = B ⟨r, by omega⟩) (w : Fin k → ℚ) :
    projPerp B' p hpk w = projPerp B p hpk w := by
  funext col; unfold projPerp
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  have hbs := bStar_eq_of_prefix_eq B B' hpk hpre l.val l.isLt
  have hsq : gsSqQ B' l.val (by omega) = gsSqQ B l.val (by omega) := by
    unfold gsSqQ; rw [hbs]
  rw [hbs, hsq]

/-- `SvpMinAt B p se` is preserved by any unimodular transformation on a subwindow
`[a, c) ⊆ [p, se)` with `p ≤ a` (covers both `p < a` subwindow ops and `p = a` primal insertion!). -/
theorem svpMinAt_of_unimod_sub {k p se a c : ℕ} {B B' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hpa : p ≤ a) (hac : a < c) (hcse : c ≤ se) (hsek : se ≤ k)
    (hunim : UnimodularOnWindow (Matrix.of B)ᵀ (Matrix.of B')ᵀ a c)
    (hgs_eq : gsSqQ B' p (by omega) ≤ gsSqQ B p (by omega))
    (hmin : SvpMinAt B p se) :
    SvpMinAt B' p se := by
  obtain ⟨U, hU, hBU⟩ := hunim
  have hB'_row : ∀ r : Fin k, ∀ col : Fin k, B' r col = ∑ t : Fin k, U t r * B t col := by
    intro r col
    have h1 := congrFun (congrFun hBU col) r
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply] at h1
    rw [h1]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hpre : ∀ r (hr : r < p), B' ⟨r, by omega⟩ = B ⟨r, by omega⟩ := by
    intro r hr; funext col; rw [hB'_row ⟨r, by omega⟩ col, Finset.sum_eq_single ⟨r, by omega⟩]
    · rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) ⟨r, by omega⟩, if_pos rfl, one_mul]
    · intro t _ hne; rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hp hse y ⟨t0, ht0_ico, hyt0⟩
  let yv : Fin k → ℤ := fun t => if p ≤ t.val ∧ t.val < se then y t.val else 0
  let z : ℕ → ℤ := fun s => if hs : s < k then (U *ᵥ yv) ⟨s, hs⟩ else 0
  -- `(U *ᵥ yv) s = 0` for all `s ≥ se`:
  have hUv_ge : ∀ s : Fin k, se ≤ s.val → (U *ᵥ yv) s = 0 := by
    intro s hs
    simp only [Matrix.mulVec, dotProduct, yv]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : p ≤ t.val ∧ t.val < se
    · by_cases hta : a ≤ t.val ∧ t.val < c
      · rw [hU.zero_below t hta.1 hta.2 s (by omega), zero_mul]
      · have hne : s ≠ t := fun h => by subst h; omega
        rw [hU.id_outside t hta s, if_neg hne, zero_mul]
    · rw [if_neg ht, mul_zero]
  -- `z` is nonzero on `[p, se)` (since `U` is invertible and identity on columns `< p`):
  have hz_nz : ∃ s ∈ Finset.Ico p se, z s ≠ 0 := by
    by_contra hall; push Not at hall
    have hUdet_sq : U.det * U.det = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hU.det_abs_one with h | h <;> rw [h] <;> decide
    let Ui : Matrix (Fin k) (Fin k) ℤ := U.det • U.adjugate
    have hli : Ui * U = 1 := by
      dsimp only [Ui]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hUdet_sq, one_smul]
    let u0 : Fin k → ℤ := fun t => if t.val < p then (U *ᵥ yv) t else 0
    have hUu0 : U *ᵥ u0 = u0 := by
      funext s; simp only [Matrix.mulVec, dotProduct, u0]
      by_cases hs : s.val < p
      · rw [if_pos hs, Finset.sum_eq_single s]
        · rw [hU.id_outside s (by omega) s, if_pos rfl, if_pos hs, one_mul]
        · intro t _ hne
          by_cases ht : t.val < p
          · rw [hU.id_outside t (by omega) s, if_neg (Ne.symm hne), zero_mul]
          · rw [if_neg ht, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t.val < p
        · have hne : s ≠ t := fun h => by subst h; exact hs ht
          rw [hU.id_outside t (by omega) s, if_neg hne, zero_mul]
        · rw [if_neg ht, mul_zero]
    have hUeq : U *ᵥ yv = U *ᵥ u0 := by
      rw [hUu0]; funext s; dsimp only [u0]
      by_cases hs : s.val < p
      · rw [if_pos hs]
      · rw [if_neg hs]
        by_cases hse' : s.val < se
        · have hzs := hall s.val (Finset.mem_Ico.mpr ⟨by omega, hse'⟩)
          dsimp only [z] at hzs; rwa [dif_pos s.isLt] at hzs
        · exact hUv_ge s (by omega)
    have hy_eq : yv = u0 := by
      have h1 := congrArg (Ui *ᵥ ·) hUeq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hli, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have ht0k : t0 < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht0_ico).2 hsek
    have h0 := congrFun hy_eq ⟨t0, ht0k⟩
    have ht0_p : p ≤ t0 := (Finset.mem_Ico.mp ht0_ico).1
    have ht0_se : t0 < se := (Finset.mem_Ico.mp ht0_ico).2
    simp only [yv, u0, if_pos (And.intro ht0_p ht0_se), if_neg (by omega : ¬t0 < p)] at h0
    exact hyt0 h0
  -- Compare `primalSqNormQ B' p se y` and `primalSqNormQ B p se z` via `projPerp`:
  have hw_eq : (fun col : Fin k => ∑ t ∈ Finset.Ico p se, if ht : t < k then (y t : ℚ) * (B' ⟨t, ht⟩ col : ℚ) else 0) =
      fun col : Fin k =>
        (∑ s : Fin p, ((U *ᵥ yv) ⟨s.val, by omega⟩ : ℚ) * (B ⟨s.val, by omega⟩ col : ℚ)) +
        (∑ s ∈ Finset.Ico p se, if hs : s < k then (z s : ℚ) * (B ⟨s, hs⟩ col : ℚ) else 0) := by
    funext col
    have h1 : ∑ t ∈ Finset.Ico p se, (if ht : t < k then (y t : ℚ) * (B' ⟨t, ht⟩ col : ℚ) else 0) =
        ∑ t : Fin k, (yv t : ℚ) * (B' t col : ℚ) := by
      rw [sum_fin_eq_sum_range]
      rw [← Finset.sum_subset (show Finset.Ico p se ⊆ Finset.range k by
        intro t ht; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hsek))]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hsek
        rw [dif_pos htk, dif_pos htk]; simp only [yv, if_pos (Finset.mem_Ico.mp ht)]
      · intro t ht hnot
        have htk : t < k := Finset.mem_range.mp ht
        rw [dif_pos htk]; simp only [yv, if_neg (fun h => hnot (Finset.mem_Ico.mpr h)), Int.cast_zero, zero_mul]
    rw [h1]
    have h2 : ∑ t : Fin k, (yv t : ℚ) * (B' t col : ℚ) =
        ∑ s : Fin k, ((U *ᵥ yv) s : ℚ) * (B s col : ℚ) := by
      have hexp : ∀ t : Fin k, (yv t : ℚ) * (B' t col : ℚ) =
          ∑ s : Fin k, (U s t : ℚ) * (yv t : ℚ) * (B s col : ℚ) := fun t => by
        rw [hB'_row t col]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [h2, sum_fin_eq_sum_range]
    rw [← Finset.sum_subset (show Finset.range se ⊆ Finset.range k by
      intro s hs; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hs) hsek))]
    · have hsplit : Finset.range se = Finset.range p ∪ Finset.Ico p se := by
        ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range p) (Finset.Ico p se) := by
        rw [Finset.disjoint_left]; intro s h1' h2'
        have := Finset.mem_range.mp h1'; have := (Finset.mem_Ico.mp h2').1; omega
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · rw [sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsp : s < p := Finset.mem_range.mp hs
        rw [dif_pos (by omega : s < k), dif_pos hsp]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hsk : s < k := lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hsek
        rw [dif_pos hsk, dif_pos hsk]; simp only [z, dif_pos hsk]
    · intro s hs hnot
      have hsk : s < k := Finset.mem_range.mp hs
      have hge : se ≤ s := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
      rw [dif_pos hsk, hUv_ge ⟨s, hsk⟩ hge, Int.cast_zero, zero_mul]
  rw [primalSqNormQ_eq_projPerp_sq B' hdet' (by omega) hse y,
      projPerp_eq_of_prefix_eq B B' (by omega) hpre, hw_eq,
      projPerp_add_prefix B hdet (by omega),
      ← primalSqNormQ_eq_projPerp_sq B hdet (by omega) hse z]
  exact hgs_eq.trans (hmin (by omega) hse z hz_nz)

/-- Establishing `SvpMinAt B_sf a c` right after `aeps_op_primal_step` from
`g * B_eu a = ∑_{t ∈ [a, c)} x t * B0 t` (`g ≠ 0`), shortest-vector optimality of `x`,
`UnimodularOnWindow B0ᵀ B_sfᵀ a c`, and `gsSqQ B_sf a = gsSqQ B_eu a`. -/
theorem svpMinAt_after_primal {k a c : ℕ} {B0 B_eu B_sf : Fin k → Fin k → ℤ} {x : ℕ → ℤ} {g : ℤ}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet_eu : (Matrix.of B_eu).det ≠ 0) (hdet_sf : (Matrix.of B_sf).det ≠ 0)
    (hac : a < c) (hck : c ≤ k) (hg_ne : g ≠ 0)
    (hpre_eu : ∀ r (hr : r < a), B_eu ⟨r, by omega⟩ = B0 ⟨r, by omega⟩)
    (hrow_eu : ∀ col : Fin k, g * B_eu ⟨a, by omega⟩ col =
      ∑ t ∈ Finset.Ico a c, if h : t < k then x t * B0 ⟨t, h⟩ col else 0)
    (hgs_sf_eq : gsSqQ B_sf a (by omega) = gsSqQ B_eu a (by omega))
    (hunim : UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B_sf)ᵀ a c)
    (hopt : ∀ y : ℕ → ℤ, (∃ m, a ≤ m ∧ m < c ∧ y m ≠ 0) →
      primalSqNormQ B0 a c x ≤ primalSqNormQ B0 a c y) :
    SvpMinAt B_sf a c := by
  have hak : a < k := by omega
  -- First prove `gsSqQ B_eu a ≤ primalSqNormQ B0 a c x` via `projPerp B0 a`:
  have hgs_le_x : gsSqQ B_eu a hak ≤ primalSqNormQ B0 a c x := by
    have hw_eq : (fun col : Fin k => ∑ t ∈ Finset.Ico a c, if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0) =
        fun col : Fin k => (g : ℚ) * (B_eu ⟨a, hak⟩ col : ℚ) := by
      funext col; have h := hrow_eu col
      have hQ : ((g * B_eu ⟨a, hak⟩ col : ℤ) : ℚ) =
          ((∑ t ∈ Finset.Ico a c, if h : t < k then x t * B0 ⟨t, h⟩ col else 0 : ℤ) : ℚ) := by exact_mod_cast h
      rw [Int.cast_mul, Int.cast_sum] at hQ
      rw [hQ]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    have hperp_eu : projPerp B0 a (by omega) (fun col => (g : ℚ) * (B_eu ⟨a, hak⟩ col : ℚ)) =
        fun col => (g : ℚ) * bStar B_eu a hak col := by
      rw [← projPerp_eq_of_prefix_eq B0 B_eu (by omega) hpre_eu]
      funext col; unfold projPerp
      have hdot_g : ∀ l : Fin a,
          (gsDot (fun c => (g : ℚ) * (B_eu ⟨a, hak⟩ c : ℚ)) (bStar B_eu l.val (by omega)) /
            gsSqQ B_eu l.val (by omega)) * bStar B_eu l.val (by omega) col =
          (g : ℚ) * gsMuQ B_eu a l.val hak (by omega) * bStar B_eu l.val (by omega) col := by
        intro l
        have h1 : gsDot (fun c => (g : ℚ) * (B_eu ⟨a, hak⟩ c : ℚ)) (bStar B_eu l.val (by omega)) =
            (g : ℚ) * gsDot (fun c => (B_eu ⟨a, hak⟩ c : ℚ)) (bStar B_eu l.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, mul_div_assoc]; rfl
      simp_rw [hdot_g]
      rw [row_eq_bStar_sum_Ico B_eu hak col, mul_add]
      have hfac : ∑ l : Fin a, (g : ℚ) * gsMuQ B_eu a l.val hak (by omega) * bStar B_eu l.val (by omega) col =
          (g : ℚ) * ∑ l : Fin a, gsMuQ B_eu a l.val hak (by omega) * bStar B_eu l.val (by omega) col := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hfac]; ring
    rw [primalSqNormQ_eq_projPerp_sq B0 hdet0 (by omega) hck x, hw_eq, hperp_eu]
    have hdot_sq : gsDot (fun col => (g : ℚ) * bStar B_eu a hak col) (fun col => (g : ℚ) * bStar B_eu a hak col) =
        (g : ℚ) ^ 2 * gsSqQ B_eu a hak := by
      unfold gsSqQ; unfold gsDot; dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
    rw [hdot_sq]
    have hg1 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
      have : (1 : ℤ) ≤ |g| := Int.one_le_abs hg_ne
      have h1 : (1 : ℚ) ≤ |(g : ℚ)| := by exact_mod_cast this
      have h2 := pow_le_pow_left₀ (by norm_num) h1 2
      rwa [sq_abs, one_pow] at h2
    exact le_mul_of_one_le_left (gsSqQ_pos B_eu hdet_eu hak).le hg1
  -- Apply the same `U`-change-of-variables as `svpMinAt_of_unimod_sub`!
  -- Wait: `hmin` on `B0` holds with `gsSqQ B_sf a` in place of `gsSqQ B0 a`!
  obtain ⟨U, hU, hBU⟩ := hunim
  have hBsf_row : ∀ r : Fin k, ∀ col : Fin k, B_sf r col = ∑ t : Fin k, U t r * B0 t col := by
    intro r col
    have h1 := congrFun (congrFun hBU col) r
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply] at h1
    rw [h1]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hpre_sf : ∀ r (hr : r < a), B_sf ⟨r, by omega⟩ = B0 ⟨r, by omega⟩ := by
    intro r hr; funext col; rw [hBsf_row ⟨r, by omega⟩ col, Finset.sum_eq_single ⟨r, by omega⟩]
    · rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) ⟨r, by omega⟩, if_pos rfl, one_mul]
    · intro t _ hne; rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro _ _ y ⟨t0, ht0_ico, hyt0⟩
  let yv : Fin k → ℤ := fun t => if a ≤ t.val ∧ t.val < c then y t.val else 0
  let z : ℕ → ℤ := fun s => if hs : s < k then (U *ᵥ yv) ⟨s, hs⟩ else 0
  have hUv_ge : ∀ s : Fin k, c ≤ s.val → (U *ᵥ yv) s = 0 := by
    intro s hs; simp only [Matrix.mulVec, dotProduct, yv]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : a ≤ t.val ∧ t.val < c
    · rw [hU.zero_below t ht.1 ht.2 s hs, zero_mul]
    · rw [if_neg ht, mul_zero]
  have hz_nz : ∃ m, a ≤ m ∧ m < c ∧ z m ≠ 0 := by
    by_contra hall; push Not at hall
    have hUdet_sq : U.det * U.det = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hU.det_abs_one with h | h <;> rw [h] <;> decide
    let Ui : Matrix (Fin k) (Fin k) ℤ := U.det • U.adjugate
    have hli : Ui * U = 1 := by
      dsimp only [Ui]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hUdet_sq, one_smul]
    let u0 : Fin k → ℤ := fun t => if t.val < a then (U *ᵥ yv) t else 0
    have hUu0 : U *ᵥ u0 = u0 := by
      funext s; simp only [Matrix.mulVec, dotProduct, u0]
      by_cases hs : s.val < a
      · rw [if_pos hs, Finset.sum_eq_single s]
        · rw [hU.id_outside s (by omega) s, if_pos rfl, if_pos hs, one_mul]
        · intro t _ hne; by_cases ht : t.val < a
          · rw [hU.id_outside t (by omega) s, if_neg (Ne.symm hne), zero_mul]
          · rw [if_neg ht, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hs]; refine Finset.sum_eq_zero fun t _ => ?_
        by_cases ht : t.val < a
        · rw [hU.id_outside t (by omega) s, if_neg (fun h => by subst h; exact hs ht), zero_mul]
        · rw [if_neg ht, mul_zero]
    have hUeq : U *ᵥ yv = U *ᵥ u0 := by
      rw [hUu0]; funext s; dsimp only [u0]
      by_cases hs : s.val < a
      · rw [if_pos hs]
      · rw [if_neg hs]; by_cases hsc : s.val < c
        · have hzs := hall s.val (by omega) hsc; dsimp only [z] at hzs; rwa [dif_pos s.isLt] at hzs
        · exact hUv_ge s (by omega)
    have hy_eq : yv = u0 := by
      have h1 := congrArg (Ui *ᵥ ·) hUeq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hli, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have ht0k : t0 < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht0_ico).2 hck
    have h0 := congrFun hy_eq ⟨t0, ht0k⟩
    have ht0_a : a ≤ t0 := (Finset.mem_Ico.mp ht0_ico).1
    have ht0_c : t0 < c := (Finset.mem_Ico.mp ht0_ico).2
    simp only [yv, u0, if_pos (And.intro ht0_a ht0_c), if_neg (by omega : ¬t0 < a)] at h0
    exact hyt0 h0
  have hw_eq : (fun col : Fin k => ∑ t ∈ Finset.Ico a c, if ht : t < k then (y t : ℚ) * (B_sf ⟨t, ht⟩ col : ℚ) else 0) =
      fun col : Fin k =>
        (∑ s : Fin a, ((U *ᵥ yv) ⟨s.val, by omega⟩ : ℚ) * (B0 ⟨s.val, by omega⟩ col : ℚ)) +
        (∑ s ∈ Finset.Ico a c, if hs : s < k then (z s : ℚ) * (B0 ⟨s, hs⟩ col : ℚ) else 0) := by
    funext col
    have h1 : ∑ t ∈ Finset.Ico a c, (if ht : t < k then (y t : ℚ) * (B_sf ⟨t, ht⟩ col : ℚ) else 0) =
        ∑ t : Fin k, (yv t : ℚ) * (B_sf t col : ℚ) := by
      rw [sum_fin_eq_sum_range]
      rw [← Finset.sum_subset (show Finset.Ico a c ⊆ Finset.range k by
        intro t ht; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hck))]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hck
        rw [dif_pos htk, dif_pos htk]; simp only [yv, if_pos (Finset.mem_Ico.mp ht)]
      · intro t ht hnot
        have htk : t < k := Finset.mem_range.mp ht
        rw [dif_pos htk]; simp only [yv, if_neg (fun h => hnot (Finset.mem_Ico.mpr h)), Int.cast_zero, zero_mul]
    rw [h1]
    have h2 : ∑ t : Fin k, (yv t : ℚ) * (B_sf t col : ℚ) =
        ∑ s : Fin k, ((U *ᵥ yv) s : ℚ) * (B0 s col : ℚ) := by
      have hexp : ∀ t : Fin k, (yv t : ℚ) * (B_sf t col : ℚ) =
          ∑ s : Fin k, (U s t : ℚ) * (yv t : ℚ) * (B0 s col : ℚ) := fun t => by
        rw [hBsf_row t col]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [h2, sum_fin_eq_sum_range]
    rw [← Finset.sum_subset (show Finset.range c ⊆ Finset.range k by
      intro s hs; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hs) hck))]
    · have hsplit : Finset.range c = Finset.range a ∪ Finset.Ico a c := by
        ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range a) (Finset.Ico a c) := by
        rw [Finset.disjoint_left]; intro s h1' h2'
        have := Finset.mem_range.mp h1'; have := (Finset.mem_Ico.mp h2').1; omega
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      · rw [sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsa : s < a := Finset.mem_range.mp hs
        rw [dif_pos (by omega : s < k), dif_pos hsa]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hsk : s < k := lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 hck
        rw [dif_pos hsk, dif_pos hsk]; simp only [z, dif_pos hsk]
    · intro s hs hnot
      have hsk : s < k := Finset.mem_range.mp hs
      have hge : c ≤ s := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
      rw [dif_pos hsk, hUv_ge ⟨s, hsk⟩ hge, Int.cast_zero, zero_mul]
  rw [primalSqNormQ_eq_projPerp_sq B_sf hdet_sf (by omega) hck y,
      projPerp_eq_of_prefix_eq B0 B_sf (by omega) hpre_sf, hw_eq,
      projPerp_add_prefix B0 hdet0 (by omega),
      ← primalSqNormQ_eq_projPerp_sq B0 hdet0 (by omega) hck z, hgs_sf_eq]
  exact hgs_le_x.trans (hopt z hz_nz)

/-- **Combined lower bound for `gsSqQ B a` after any `UnimodularOnWindow B0ᵀ Bᵀ a c`:**
if `a ≥ 1` and `SvpMinAt B0 (a - 1) se` holds (with `se ≤ k`), then EITHER
`se > a ∧ gsSqQ B0 (a - 1) ≤ (50/37) * gsSqQ B a`, OR
`∃ t, max a se ≤ t ∧ t < c ∧ gsSqQ B0 t ≤ gsSqQ B a`! -/
theorem gsSqQ_ge_of_unimod_svp {k a c se : ℕ} {B0 B : Fin k → Fin k → ℤ}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (ha1 : 1 ≤ a) (hac : a < c) (hck : c ≤ k) (hsek : se ≤ k)
    (hunim : UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B)ᵀ a c)
    (hmin : a < se → SvpMinAt B0 (a - 1) se) :
    (a < se ∧ gsSqQ B0 (a - 1) (by omega) ≤ ((50 : ℚ) / 37) * gsSqQ B a (by omega)) ∨
    (∃ (t : ℕ) (_ht1 : max a se ≤ t) (ht2 : t < c), gsSqQ B0 t (by omega) ≤ gsSqQ B a (by omega)) := by
  obtain ⟨t_max, U, htm_a, htm_c, hU, hBU, htm_nz, hzero_gt, hgs_tm⟩ :=
    gsSqQ_ge_of_unimod_window hdet0 hdet hac hck hunim
  by_cases hlt : t_max < se
  · left
    have hase : a < se := by omega
    refine ⟨hase, ?_⟩
    have hB_row : ∀ r : Fin k, ∀ col : Fin k, B r col = ∑ t : Fin k, U t r * B0 t col := by
      intro r col
      have h1 := congrFun (congrFun hBU col) r
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply] at h1
      rw [h1]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hpre : ∀ r (hr : r < a), B ⟨r, by omega⟩ = B0 ⟨r, by omega⟩ := by
      intro r hr; funext col; rw [hB_row ⟨r, by omega⟩ col, Finset.sum_eq_single ⟨r, by omega⟩]
      · rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) ⟨r, by omega⟩, if_pos rfl, one_mul]
      · intro t _ hne; rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hak : a < k := by omega
    have ham1k : a - 1 < k := by omega
    let μ : ℚ := gsMuQ B a (a - 1) hak ham1k
    let q : ℤ := ⌊μ + 1 / 2⌋
    have hq_lo : (q : ℚ) ≤ μ + 1 / 2 := Int.floor_le (μ + 1 / 2)
    have hq_hi : μ + 1 / 2 < (q : ℚ) + 1 := Int.lt_floor_add_one (μ + 1 / 2)
    have hdiff_sq : (μ - (q : ℚ)) ^ 2 ≤ 1 / 4 := by nlinarith
    let y : ℕ → ℤ := fun t =>
      if t = a - 1 then U ⟨a - 1, ham1k⟩ ⟨a, hak⟩ - q
      else if h : a ≤ t ∧ t < se then U ⟨t, by omega⟩ ⟨a, hak⟩
      else 0
    have hy_nz : ∃ t ∈ Finset.Ico (a - 1) se, y t ≠ 0 := by
      refine ⟨t_max, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, ?_⟩
      dsimp only [y]
      rw [if_neg (by omega), dif_pos ⟨htm_a, hlt⟩]
      exact htm_nz
    have hsvp := hmin hase ham1k hsek y hy_nz
    have hw_eq : (fun col : Fin k => ∑ t ∈ Finset.Ico (a - 1) se, if h : t < k then (y t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0) =
        fun col : Fin k =>
          (∑ s : Fin (a - 1), (-(U ⟨s.val, by omega⟩ ⟨a, hak⟩ : ℚ)) * (B0 ⟨s.val, by omega⟩ col : ℚ)) +
          ((B ⟨a, hak⟩ col : ℚ) - (q : ℚ) * (B ⟨a - 1, ham1k⟩ col : ℚ)) := by
      funext col
      have hBa1_eq : B ⟨a - 1, ham1k⟩ col = B0 ⟨a - 1, ham1k⟩ col := congrFun (hpre (a - 1) (by omega)) col
      have hBa : (B ⟨a, hak⟩ col : ℚ) =
          (∑ s : Fin (a - 1), (U ⟨s.val, by omega⟩ ⟨a, hak⟩ : ℚ) * (B0 ⟨s.val, by omega⟩ col : ℚ)) +
          (U ⟨a - 1, ham1k⟩ ⟨a, hak⟩ : ℚ) * (B0 ⟨a - 1, ham1k⟩ col : ℚ) +
          ∑ t ∈ Finset.Ico a se, if h : t < k then (U ⟨t, h⟩ ⟨a, hak⟩ : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0 := by
        rw [hB_row ⟨a, hak⟩ col]; push_cast
        rw [sum_fin_eq_sum_range]
        rw [← Finset.sum_subset (show Finset.range se ⊆ Finset.range k by
          intro t ht; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ht) hsek))]
        · have hsp : Finset.range se = Finset.range a ∪ Finset.Ico a se := by
            ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hd : Disjoint (Finset.range a) (Finset.Ico a se) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
          rw [hsp, Finset.sum_union hd]
          congr 1
          have hrg : Finset.range a = insert (a - 1) (Finset.range (a - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
          rw [hrg, Finset.sum_insert Finset.notMem_range_self, add_comm, dif_pos ham1k]
          congr 1
          rw [sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs1 : s < a - 1 := Finset.mem_range.mp hs
          rw [dif_pos (by omega : s < k), dif_pos hs1]
        · intro t ht hnot
          have htk : t < k := Finset.mem_range.mp ht
          have hge : se ≤ t := by by_contra hlt'; exact hnot (Finset.mem_range.mpr (by omega))
          rw [dif_pos htk, hzero_gt t htk (by omega), Int.cast_zero, zero_mul]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a - 1 < se), dif_pos ham1k, show a - 1 + 1 = a by omega]
      have hy_a1 : y (a - 1) = U ⟨a - 1, ham1k⟩ ⟨a, hak⟩ - q := by dsimp only [y]; rw [if_pos rfl]
      have htail : ∑ t ∈ Finset.Ico a se, (if h : t < k then (y t : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0) =
          ∑ t ∈ Finset.Ico a se, if h : t < k then (U ⟨t, h⟩ ⟨a, hak⟩ : ℚ) * (B0 ⟨t, h⟩ col : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht1 : a ≤ t := (Finset.mem_Ico.mp ht).1
        have ht2 : t < se := (Finset.mem_Ico.mp ht).2
        have htk : t < k := by omega
        rw [dif_pos htk, dif_pos htk]; dsimp only [y]
        rw [if_neg (by omega), dif_pos ⟨ht1, ht2⟩]
      rw [hy_a1, htail, hBa, hBa1_eq]; push_cast
      have hneg : ∑ s : Fin (a - 1), -(U ⟨s.val, by omega⟩ ⟨a, hak⟩ : ℚ) * (B0 ⟨s.val, by omega⟩ col : ℚ) =
          -(∑ s : Fin (a - 1), (U ⟨s.val, by omega⟩ ⟨a, hak⟩ : ℚ) * (B0 ⟨s.val, by omega⟩ col : ℚ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hneg]; ring
    have hpre_m1 : ∀ r (hr : r < a - 1), B ⟨r, by omega⟩ = B0 ⟨r, by omega⟩ :=
      fun r hr => hpre r (by omega)
    have hperp_v : projPerp B (a - 1) (by omega) (fun col => (B ⟨a, hak⟩ col : ℚ) - (q : ℚ) * (B ⟨a - 1, ham1k⟩ col : ℚ)) =
        fun col => bStar B a hak col + (μ - (q : ℚ)) * bStar B (a - 1) ham1k col := by
      funext col; unfold projPerp
      have hdot_v : ∀ l : Fin (a - 1),
          (gsDot (fun c => (B ⟨a, hak⟩ c : ℚ) - (q : ℚ) * (B ⟨a - 1, ham1k⟩ c : ℚ)) (bStar B l.val (by omega)) /
            gsSqQ B l.val (by omega)) * bStar B l.val (by omega) col =
          (gsMuQ B a l.val hak (by omega) - (q : ℚ) * gsMuQ B (a - 1) l.val ham1k (by omega)) *
            bStar B l.val (by omega) col := by
        intro l
        have h1 : gsDot (fun c => (B ⟨a, hak⟩ c : ℚ) - (q : ℚ) * (B ⟨a - 1, ham1k⟩ c : ℚ)) (bStar B l.val (by omega)) =
            gsDot (fun c => (B ⟨a, hak⟩ c : ℚ)) (bStar B l.val (by omega)) -
            (q : ℚ) * gsDot (fun c => (B ⟨a - 1, ham1k⟩ c : ℚ)) (bStar B l.val (by omega)) := by
          unfold gsDot; simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, sub_div, mul_div_assoc]; rfl
      simp_rw [hdot_v]
      rw [row_eq_bStar_sum_Ico B hak col, row_eq_bStar_sum_Ico B ham1k col]
      have hsplit_a : ∑ l : Fin a, gsMuQ B a l.val hak (by omega) * bStar B l.val (by omega) col =
          (∑ l : Fin (a - 1), gsMuQ B a l.val hak (by omega) * bStar B l.val (by omega) col) +
          μ * bStar B (a - 1) ham1k col := by
        have hrg : Finset.range a = insert (a - 1) (Finset.range (a - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
        rw [sum_fin_eq_sum_range, hrg, Finset.sum_insert Finset.notMem_range_self, add_comm,
            dif_pos (by omega : a - 1 < a)]
        congr 1
        rw [sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl1 : l < a - 1 := Finset.mem_range.mp hl
        rw [dif_pos (by omega : l < a), dif_pos hl1]
      rw [hsplit_a]
      have hsub_sum : ∑ l : Fin (a - 1),
            (gsMuQ B a l.val hak (by omega) - (q : ℚ) * gsMuQ B (a - 1) l.val ham1k (by omega)) *
              bStar B l.val (by omega) col =
          (∑ l : Fin (a - 1), gsMuQ B a l.val hak (by omega) * bStar B l.val (by omega) col) -
          (q : ℚ) * ∑ l : Fin (a - 1), gsMuQ B (a - 1) l.val ham1k (by omega) * bStar B l.val (by omega) col := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsub_sum]; ring
    have hpr_eq : primalSqNormQ B0 (a - 1) se y =
        gsSqQ B a hak + (μ - (q : ℚ)) ^ 2 * gsSqQ B (a - 1) ham1k := by
      rw [primalSqNormQ_eq_projPerp_sq B0 hdet0 (by omega) hsek y, hw_eq,
          projPerp_add_prefix B0 hdet0 (by omega),
          ← projPerp_eq_of_prefix_eq B0 B (by omega) hpre_m1, hperp_v]
      unfold gsSqQ; unfold gsDot
      have horth : ∑ col : Fin k, bStar B a hak col * bStar B (a - 1) ham1k col = 0 :=
        (bStar_props B hdet a hak).1 (a - 1) (by omega)
      have hexp : ∑ col : Fin k, (bStar B a hak col + (μ - (q : ℚ)) * bStar B (a - 1) ham1k col) *
            (bStar B a hak col + (μ - (q : ℚ)) * bStar B (a - 1) ham1k col) =
          (∑ col : Fin k, bStar B a hak col * bStar B a hak col) +
          2 * (μ - (q : ℚ)) * (∑ col : Fin k, bStar B a hak col * bStar B (a - 1) ham1k col) +
          (μ - (q : ℚ)) ^ 2 * (∑ col : Fin k, bStar B (a - 1) ham1k col * bStar B (a - 1) ham1k col) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [hexp, horth, mul_zero, add_zero]
    have hgs_m1_eq : gsSqQ B (a - 1) ham1k = gsSqQ B0 (a - 1) ham1k := by
      unfold gsSqQ; rw [bStar_eq_of_prefix_eq B0 B (by omega) hpre (a - 1) (by omega)]
    rw [hpr_eq, hgs_m1_eq] at hsvp
    have hgs_m1_nn : 0 ≤ gsSqQ B0 (a - 1) ham1k := (gsSqQ_pos B0 hdet0 ham1k).le
    have hgs_a_nn : 0 ≤ gsSqQ B a hak := (gsSqQ_pos B hdet hak).le
    nlinarith
  · right
    exact ⟨t_max, max_le_iff.mpr ⟨htm_a, by omega⟩, htm_c, hgs_tm⟩

/-! ### 6C. Decidable `PhaseTrack`, `AepsPhaseInv`, and Unconditional `certificate_dim32` -/

/-- Dirty-row tracking state: `clean` (all rows `< cleanHi` clean) or `primal p cp` (rows
`(p, cp)` dirty from immediately preceding `PrimalSvp p cp`, with full `DirtyPrimalWit`). -/
inductive DirtyState
  | clean
  | primal (p cp : ℕ)
  deriving Repr, DecidableEq

/-- Abstract schedule-phase tracker for primal-only `dim-32` schedules (`ops25..ops32`).
Tracks the pairwise exponent matrix `M[l][j]` (`gsSqQ B l ≤ (50/37)^(M l j) * gsSqQ B j`),
SVP-minimality windows `svpEnd`, size-reduced prefix `redEnd`, clean prefix watermark `cleanHi`,
active dirty primal window `dirty`, and immediately preceding LLL window `lastLll`. -/
structure PhaseTrack where
  k : ℕ
  initialized : Bool
  M : List (List ℕ)
  svpEnd : List ℕ
  redEnd : ℕ
  cleanHi : ℕ
  dirty : DirtyState
  lastLll : Option (ℕ × ℕ)
  deriving Repr, DecidableEq

/-- Lookup `M[l][j]` with safe default `0`. -/
def PhaseTrack.getM (tr : PhaseTrack) (l j : ℕ) : ℕ :=
  ((tr.M[l]?).getD [])[j]?.getD 0

/-- Lookup `svpEnd[p]` with safe default `0`. -/
def PhaseTrack.getSe (tr : PhaseTrack) (p : ℕ) : ℕ :=
  tr.svpEnd[p]?.getD 0

/-- Initial tracker state for dimension `k` (before the initial `.lll 0 k`). -/
def initTrack (k : ℕ) : PhaseTrack :=
  { k := k
    initialized := false
    M := List.ofFn fun (l : Fin k) => List.ofFn fun (j : Fin k) => if l.val < j.val then j.val - l.val else 0
    svpEnd := List.replicate k 0
    redEnd := 0
    cleanHi := k
    dirty := .clean
    lastLll := none }

/-- Tail-recursive maximum of `f t` for `cur ≤ t < cur + len` with accumulator `acc`. -/
def maxRangeAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | cur, len + 1, acc => maxRangeAux f (cur + 1) len (Nat.max acc (f cur))

/-- Maximum of `f t` over `lo ≤ t < hi` (`0` if empty). -/
def maxRange (lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  maxRangeAux f lo (hi - lo) 0

private theorem le_maxRangeAux (f : ℕ → ℕ) :
    ∀ (len cur acc : ℕ), acc ≤ maxRangeAux f cur len acc ∧
      ∀ t, cur ≤ t → t < cur + len → f t ≤ maxRangeAux f cur len acc
  | 0, cur, acc => ⟨le_rfl, fun _ h1 h2 => by omega⟩
  | len + 1, cur, acc => by
      have ih := le_maxRangeAux f len (cur + 1) (Nat.max acc (f cur))
      refine ⟨(Nat.le_max_left _ _).trans ih.1, fun t h1 h2 => ?_⟩
      by_cases ht : t = cur
      · subst ht; exact (Nat.le_max_right _ _).trans ih.1
      · exact ih.2 t (by omega) (by omega)

theorem le_maxRange {lo hi t : ℕ} (f : ℕ → ℕ) (h1 : lo ≤ t) (h2 : t < hi) :
    f t ≤ maxRange lo hi f :=
  (le_maxRangeAux f (hi - lo) lo 0).2 t h1 (by omega)

/-- Updated `M[l][a]` value for `l < a` during `.lll a c` (`a > 0`). -/
def lllMa (tr : PhaseTrack) (a c l : ℕ) : ℕ :=
  let se := tr.getSe (a - 1)
  let base := if a < se then (if l == a - 1 then 0 else tr.getM l (a - 1)) + 1 else 0
  Nat.max base (maxRange (Nat.max a se) c (fun t => tr.getM l t))

/-- Row-0 gap required for `.lll a c` (`a > 0`) under exact-rem `BASIS-W`:
`max( max_{1 ≤ j < a} (M[0][j] - j), lllMa 0 - a )`. -/
def lllGap0 (tr : PhaseTrack) (a c : ℕ) : ℕ :=
  let oldGap0 := maxRange 1 a fun j => tr.getM 0 j - j
  let newGap0 := if 0 < a then lllMa tr a c 0 - a else 0
  Nat.max oldGap0 newGap0

/-- Full pairwise gap required for `.lll a c` (`a > 0`) under exact-rem `BASIS-W`:
`max( max_{0 ≤ l < j < a} (M[l][j] - (j - l)), max_{0 ≤ l < a} (lllMa l - (a - l)) )`. -/
def lllGap (tr : PhaseTrack) (a c : ℕ) : ℕ :=
  let oldGap := maxRange 0 a fun l => maxRange (l + 1) a fun j => tr.getM l j - (j - l)
  let newGap := maxRange 0 a fun l => lllMa tr a c l - (a - l)
  Nat.max oldGap newGap

/-- One-step abstract check & transition for `PhaseTrack` (`dim-32`, `cleanHi` watermark + split gap). -/
def stepTrack (tr : PhaseTrack) (op : AepsOp) : Option PhaseTrack :=
  match op with
  | .dualSvp _ _ => none
  | .lll a c =>
      if !(a < c && c ≤ tr.cleanHi && a ≤ tr.redEnd) then none
      else if a == 0 then
        let dirtyOk := match tr.dirty with
          | .clean => true
          | .primal p _ => c ≤ p + 1
        if !dirtyOk then none
        else
          let colMax := List.ofFn fun (j : Fin tr.k) =>
            if c ≤ j.val then maxRange 0 c (fun s => tr.getM s j.val) else 0
          let newM := List.ofFn fun (l : Fin tr.k) => List.ofFn fun (j : Fin tr.k) =>
            if l.val < c && l.val < j.val && j.val < c then j.val - l.val
            else if l.val < c && c ≤ j.val then colMax[j.val]?.getD 0
            else tr.getM l.val j.val
          let newSe := List.replicate tr.k 0
          let newCleanHi := match tr.dirty with
            | .clean => tr.cleanHi
            | .primal p cp => if cp ≤ c then tr.cleanHi else Nat.min tr.cleanHi (Nat.min c (p + 1))
          some { tr with
            initialized := tr.initialized || (c == tr.k)
            M := newM
            svpEnd := newSe
            redEnd := c
            cleanHi := newCleanHi
            dirty := .clean
            lastLll := some (0, c) }
      else
        if !tr.initialized then none
        else
          let dirtyOk := match tr.dirty with
            | .clean => true
            | .primal p cp => p + 1 == a && cp == c
          if !dirtyOk then none
          else if !(lllGap0 tr a c ≤ capQPrimal (c - 1) && lllGap tr a c ≤ capRowPrimal (c - 1) && c - 1 ≤ 31) then none
          else
            let ma := List.ofFn fun (l : Fin a) => lllMa tr a c l.val
            let colMax := List.ofFn fun (j : Fin tr.k) =>
              if c ≤ j.val then maxRange a c (fun s => tr.getM s j.val) else 0
            let newM := List.ofFn fun (l : Fin tr.k) => List.ofFn fun (j : Fin tr.k) =>
              if l.val < a && a ≤ j.val && j.val < c then ma[l.val]?.getD 0 + (j.val - a)
              else if a ≤ l.val && l.val < j.val && j.val < c then j.val - l.val
              else if a ≤ l.val && l.val < c && c ≤ j.val then colMax[j.val]?.getD 0
              else tr.getM l.val j.val
            let newSe := List.ofFn fun (t : Fin tr.k) =>
              if a ≤ t.val && t.val < c then 0
              else if t.val < a && tr.getSe t.val < c then 0
              else if c ≤ t.val then 0
              else tr.getSe t.val
            some { tr with
              M := newM
              svpEnd := newSe
              redEnd := c
              dirty := .clean
              lastLll := some (a, c) }
  | .primalSvp a c =>
      let dirtyOk := match tr.dirty with
        | .clean => true
        | .primal _ _ => false
      let lllOk := match tr.lastLll with
        | none => false
        | some (a0, c0) => a0 ≤ a && c ≤ c0
      if !(tr.initialized && a < c && c ≤ tr.cleanHi && c ≤ 32 && c - a ≤ 16 && dirtyOk && lllOk) then none
      else
        let sameA := match tr.lastLll with
          | some (a0, c0) => a0 == a && c ≤ c0
          | none => false
        let se := if a > 0 then tr.getSe (a - 1) else 0
        let rowMax := List.ofFn fun (l : Fin a) => maxRange a c (fun t => tr.getM l.val t)
        let colMax := List.ofFn fun (j : Fin tr.k) =>
          if c ≤ j.val then maxRange a c (fun s => tr.getM s j.val) else 0
        let newM := List.ofFn fun (l : Fin tr.k) => List.ofFn fun (j : Fin tr.k) =>
          if l.val < a && j.val == a then
            if sameA then tr.getM l.val a
            else if c ≤ se then (if l.val == a - 1 then 0 else tr.getM l.val (a - 1)) + 1
            else rowMax[l.val]?.getD 0
          else if a < l.val && l.val < c && c ≤ j.val then colMax[j.val]?.getD 0
          else if l.val < a && a < j.val && j.val < c then rowMax[l.val]?.getD 0
          else tr.getM l.val j.val
        let newSe := List.ofFn fun (t : Fin tr.k) =>
          if t.val == a then c
          else if a < t.val && t.val < c then 0
          else if t.val < a && tr.getSe t.val < c then 0
          else if c ≤ t.val then 0
          else tr.getSe t.val
        some { tr with
          M := newM
          svpEnd := newSe
          redEnd := a + 1
          dirty := .primal a c
          lastLll := none }

/-- Check that every op in `ops` passes `stepTrack` sequentially from `tr`. -/
def trackOpsOk : PhaseTrack → List AepsOp → Bool
  | _, [] => true
  | tr, op :: rest =>
      match stepTrack tr op with
      | none => false
      | some tr' => trackOpsOk tr' rest

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- Kernel-checked `trackOpsOk` for all eight `dim-32` schedules `ops25..ops32`! -/
theorem trackOpsOk_dim33 (k : ℕ) (hk25 : 25 ≤ k) (hk32 : k ≤ 32) :
    trackOpsOk (initTrack k) (schedOps k) = true := by
  interval_cases k <;> decide +kernel

/-- `gsSqQ` of a row `B_eu p` with `g * B_eu p = ∑_{t ∈ [p, cp)} x t * B_orig t` (`g ≠ 0`)
and `UnimodularOnWindow B_origᵀ B_euᵀ p cp` is bounded below by `gsSqQ B_orig t_max` for the
largest nonzero index `t_max ∈ [p, cp)` of `x`. -/
theorem gsSqQ_eu_ge_tmax {k p cp t_max : ℕ} {B_orig B_eu : Fin k → Fin k → ℤ}
    {x : ℕ → ℤ} {g : ℤ}
    (hdet0 : (Matrix.of B_orig).det ≠ 0) (hdet_eu : (Matrix.of B_eu).det ≠ 0)
    (hpt : p ≤ t_max) (htc : t_max < cp) (hcpk : cp ≤ k) (hg_ne : g ≠ 0)
    (hx_nz : x t_max ≠ 0) (hx_gt : ∀ s, t_max < s → s < cp → x s = 0)
    (hunim : UnimodularOnWindow (Matrix.of B_orig)ᵀ (Matrix.of B_eu)ᵀ p cp)
    (hrow_eu : ∀ col : Fin k, g * B_eu ⟨p, by omega⟩ col =
      ∑ t ∈ Finset.Ico p cp, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0) :
    gsSqQ B_orig t_max (by omega) ≤ gsSqQ B_eu p (by omega) := by
  obtain ⟨U, hU, hBU⟩ := hunim
  have hpk : p < k := by omega
  have htmk : t_max < k := by omega
  have hB_row : ∀ r : Fin k, ∀ col : Fin k, B_eu r col = ∑ t : Fin k, U t r * B_orig t col := by
    intro r col
    have h1 := congrFun (congrFun hBU col) r
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply] at h1
    rw [h1]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- Linear independence of rows of `B_orig` (since `det B_orig ≠ 0`) forces `g * U t p = x t` on `[p, cp)`:
  have hlin : ∀ t : Fin k, g * U t ⟨p, hpk⟩ = if p ≤ t.val ∧ t.val < cp then x t.val else 0 := by
    let v : Fin k → ℤ := fun t => g * U t ⟨p, hpk⟩ - (if p ≤ t.val ∧ t.val < cp then x t.val else 0)
    have hmul0 : (Matrix.of B_orig)ᵀ *ᵥ v = 0 := by
      funext col; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply, v]
      have h1 : ∑ t : Fin k, B_orig t col * (g * U t ⟨p, hpk⟩) = g * B_eu ⟨p, hpk⟩ col := by
        rw [hB_row ⟨p, hpk⟩ col, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have h2 : ∑ t : Fin k, B_orig t col * (if p ≤ t.val ∧ t.val < cp then x t.val else 0) =
          ∑ t ∈ Finset.Ico p cp, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0 := by
        rw [sum_fin_eq_sum_range]
        rw [← Finset.sum_subset (show Finset.Ico p cp ⊆ Finset.range k by
          intro t ht; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hcpk))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hcpk
          rw [dif_pos htk, dif_pos htk, if_pos (Finset.mem_Ico.mp ht), mul_comm]
        · intro t ht hnot
          have htk : t < k := Finset.mem_range.mp ht
          rw [dif_pos htk, if_neg (by simpa [Finset.mem_Ico] using hnot), mul_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, hrow_eu col, sub_self]
    have hdetT : ((Matrix.of B_orig)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
    have hv0 : v = 0 := by
      have hadj := congrArg (((Matrix.of B_orig)ᵀ).adjugate *ᵥ ·) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at hadj
      funext t
      have ht0 := congrFun hadj t
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Pi.zero_apply] at ht0
      exact (mul_eq_zero.mp ht0).resolve_left hdetT
    intro t; have := congrFun hv0 t; dsimp only [v, Pi.zero_apply] at this; omega
  have hUtm_nz : U ⟨t_max, htmk⟩ ⟨p, hpk⟩ ≠ 0 := by
    intro h0; have h1 := hlin ⟨t_max, htmk⟩
    rw [h0, mul_zero, if_pos ⟨hpt, htc⟩] at h1; exact hx_nz h1.symm
  have hU_gt0 : ∀ t (ht : t < k), t_max < t → U ⟨t, ht⟩ ⟨p, hpk⟩ = 0 := by
    intro t ht hgt
    have h1 := hlin ⟨t, ht⟩
    dsimp only at h1
    by_cases htc' : t < cp
    · rw [if_pos ⟨by omega, htc'⟩, hx_gt t hgt htc'] at h1
      exact (mul_eq_zero.mp h1).resolve_left hg_ne
    · rw [if_neg (by omega)] at h1
      exact (mul_eq_zero.mp h1).resolve_left hg_ne
  -- Cauchy–Schwarz between `bStar B_eu p` and `bStar B_orig t_max`:
  have hpre : ∀ r (hr : r < p), B_eu ⟨r, by omega⟩ = B_orig ⟨r, by omega⟩ := by
    intro r hr; funext col; rw [hB_row ⟨r, by omega⟩ col, Finset.sum_eq_single ⟨r, by omega⟩]
    · rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) ⟨r, by omega⟩, if_pos rfl, one_mul]
    · intro t _ hne; rw [hU.id_outside ⟨r, by omega⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot_bs : gsDot (bStar B_eu p hpk) (bStar B_orig t_max htmk) =
      (U ⟨t_max, htmk⟩ ⟨p, hpk⟩ : ℚ) * gsSqQ B_orig t_max htmk := by
    have h1 : gsDot (bStar B_eu p hpk) (bStar B_orig t_max htmk) =
        gsDot (fun col => (B_eu ⟨p, hpk⟩ col : ℚ)) (bStar B_orig t_max htmk) := by
      have hsum0 : ∑ col : Fin k,
          (∑ l : Fin p, gsMuQ B_eu p l.val hpk (by omega) * bStar B_eu l.val (by omega) col) *
            bStar B_orig t_max htmk col = 0 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hfac : ∑ col : Fin k, gsMuQ B_eu p l.val hpk (by omega) * bStar B_eu l.val (by omega) col *
            bStar B_orig t_max htmk col =
            gsMuQ B_eu p l.val hpk (by omega) * gsDot (bStar B_eu l.val (by omega)) (bStar B_orig t_max htmk) := by
          unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
        rw [hfac, bStar_eq_of_prefix_eq B_orig B_eu (by omega) hpre l.val l.isLt,
            gsDot_comm, (bStar_props B_orig hdet0 t_max htmk).1 l.val (by omega), mul_zero]
      unfold gsDot
      have hexp : ∑ col : Fin k, (B_eu ⟨p, hpk⟩ col : ℚ) * bStar B_orig t_max htmk col =
          ∑ col : Fin k, bStar B_eu p hpk col * bStar B_orig t_max htmk col +
          ∑ col : Fin k, (∑ l : Fin p, gsMuQ B_eu p l.val hpk (by omega) * bStar B_eu l.val (by omega) col) *
            bStar B_orig t_max htmk col := by
        simp_rw [row_eq_bStar_sum_Ico B_eu hpk, add_mul, Finset.sum_add_distrib]
      linarith
    rw [h1]; unfold gsDot
    have h2 : ∀ col : Fin k, (B_eu ⟨p, hpk⟩ col : ℚ) * bStar B_orig t_max htmk col =
        ∑ t : Fin k, (U t ⟨p, hpk⟩ : ℚ) * ((B_orig t col : ℚ) * bStar B_orig t_max htmk col) := fun col => by
      rw [hB_row ⟨p, hpk⟩ col]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [h2]; rw [Finset.sum_comm, Finset.sum_eq_single ⟨t_max, htmk⟩]
    · rw [← Finset.mul_sum]
      exact congrArg _ (gsDot_row_bStar_self B_orig hdet0 htmk)
    · intro t _ hne
      by_cases hlt : t.val < t_max
      · rw [← Finset.mul_sum]
        have horth : ∑ col : Fin k, (B_orig t col : ℚ) * bStar B_orig t_max htmk col = 0 :=
          gsDot_row_bStar_eq_zero_of_lt B_orig hdet0 t.isLt htmk hlt
        rw [horth, mul_zero]
      · rw [hU_gt0 t.val t.isLt (by have : t.val ≠ t_max := fun h => hne (Fin.ext h); omega)]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcs := Gen.gsDot_sq_le (bStar B_eu p hpk) (bStar B_orig t_max htmk)
  rw [hdot_bs] at hcs
  have hgs_pos := gsSqQ_pos B_orig hdet0 htmk
  have hu1 : (1 : ℚ) ≤ (U ⟨t_max, htmk⟩ ⟨p, hpk⟩ : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ |U ⟨t_max, htmk⟩ ⟨p, hpk⟩| := Int.one_le_abs hUtm_nz
    have h1 : (1 : ℚ) ≤ |(U ⟨t_max, htmk⟩ ⟨p, hpk⟩ : ℚ)| := by exact_mod_cast this
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2
    rwa [sq_abs, one_pow] at h2
  have h1 : (gsSqQ B_orig t_max htmk) ^ 2 ≤ gsSqQ B_eu p hpk * gsSqQ B_orig t_max htmk := by
    have hsq : (U ⟨t_max, htmk⟩ ⟨p, hpk⟩ : ℚ) ^ 2 * (gsSqQ B_orig t_max htmk) ^ 2 ≤
        gsSqQ B_eu p hpk * gsSqQ B_orig t_max htmk := by simpa only [mul_pow, gsSqQ] using hcs
    have hge : (gsSqQ B_orig t_max htmk) ^ 2 ≤ (U ⟨t_max, htmk⟩ ⟨p, hpk⟩ : ℚ) ^ 2 * (gsSqQ B_orig t_max htmk) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hu1
    linarith
  nlinarith

/-- Semantic witness for a dirty primal window `dirty = .primal p cp` on basis `B`. -/
structure DirtyPrimalWit {k : ℕ} (B : Fin k → Fin k → ℤ) (p cp : ℕ) : Prop where
  hp_lt : p < cp
  hcp_le : cp ≤ k
  hcp32 : cp ≤ 32
  hd16 : cp - p ≤ 16
  hsvp : SvpMinAt B p cp
  wit : ∃ (B_orig : Fin k → Fin k → ℤ) (x : ℕ → ℤ),
    (Matrix.of B_orig).det ≠ 0 ∧
    (∀ r (hr : r < p), B ⟨r, by omega⟩ = B_orig ⟨r, by omega⟩) ∧
    (∀ r s, r < cp → s < r → |muN B_orig r s| ≤ (1 : ℚ) / 2) ∧
    (∀ s (hps : p ≤ s) (hsc : s < cp), ∀ r (hpr : p ≤ r) (hrs : r < s),
      gsSqQ B_orig r (by omega) ≤ ((50 : ℚ) / 37) ^ (s - r) * gsSqQ B_orig s (by omega)) ∧
    primalSqNormQ B_orig p cp x ≤ gsSqQ B_orig p (by omega) ∧
    (∀ r (hr : r < cp), rowSqQ B_orig r (by omega) ≤ 9 * (2 : ℚ) ^ 53) ∧
    (∀ t_max (hpt : p ≤ t_max) (htc : t_max < cp), x t_max ≠ 0 →
      (∀ s, t_max < s → s < cp → x s = 0) →
      gsSqQ B_orig t_max (by omega) ≤ gsSqQ B p (by omega)) ∧
    (∀ i (hpi : p < i) (hic : i < cp),
      B ⟨i, by omega⟩ = B_orig ⟨i, by omega⟩ ∨
      B ⟨i, by omega⟩ = B_orig ⟨i - 1, by omega⟩ ∨
      ∃ (v u g_cur g_prev : ℤ) (v_i : Fin k → ℤ),
        (∃ t ∈ Finset.Ico i cp, x t ≠ 0) ∧
        0 < g_cur.natAbs ∧ 0 < g_prev.natAbs ∧
        g_cur.natAbs * v.natAbs ≤ (x (i - 1)).natAbs ∧
        g_cur.natAbs * u.natAbs ≤ g_prev.natAbs ∧
        (∀ col : Fin k, B ⟨i, by omega⟩ col = v * B_orig ⟨i - 1, by omega⟩ col + u * v_i col) ∧
        (∀ col : Fin k, g_prev * v_i col =
          ∑ t ∈ Finset.Ico i cp, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0))

/-- Full semantic invariant linking a concrete basis `B : Fin k → Fin k → ℤ` to an abstract
`PhaseTrack` state `tr`. -/
structure BasisPhaseInv {k : ℕ} (tr : PhaseTrack) (B : Fin k → Fin k → ℤ) : Prop where
  hk : tr.k = k
  hcleanHi_le : tr.cleanHi ≤ k
  hdet : (Matrix.of B).det ≠ 0
  hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 53
  hrow_clean : ∀ r (hr : r < k), r < tr.cleanHi →
    (match tr.dirty with
     | .clean => True
     | .primal p cp => ¬(p < r ∧ r < cp)) →
    rowSqQ B r hr ≤ 9 * (2 : ℚ) ^ 53
  hred : ∀ r (hr : r < tr.redEnd), ∀ (hrk : r < k), ∀ l, l < r →
    2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)
  hM : tr.initialized = true →
    ∀ l j (hlj : l < j) (hjk : j < k), j < tr.cleanHi →
      (match tr.dirty with
       | .clean => True
       | .primal p cp => ¬(p < j ∧ j < cp)) →
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (tr.getM l j) * gsSqQ B j hjk
  hse : tr.initialized = true →
    ∀ p (hpk : p < k), p < tr.getSe p → tr.getSe p ≤ k ∧ SvpMinAt B p (tr.getSe p)
  hdirty : ∀ p cp, tr.dirty = .primal p cp → DirtyPrimalWit B p cp
  hdirty_se : ∀ p cp, tr.dirty = .primal p cp → tr.getSe p = cp
  hlastLll : ∀ a0 c0, tr.lastLll = some (a0, c0) →
    a0 < c0 ∧ c0 ≤ k ∧
    (∀ r (hr : r < c0), ∀ l, l < r →
      2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) ∧
    (∀ t, a0 + 1 ≤ t → t < c0 →
      (99 : ℤ) * bD (gramMat B) t ^ 2 -
        (100 : ℤ) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
        (100 : ℤ) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) ∧
    (0 < a0 → ∀ (ha0k : a0 < k), ∃ B_pre : Fin k → Fin k → ℤ,
      (Matrix.of B_pre).det ≠ 0 ∧
      UnimodularOnWindow (Matrix.of B_pre)ᵀ (Matrix.of B)ᵀ a0 c0 ∧
      ∀ l (hla : l < a0), ∀ B_any : Fin k → Fin k → ℤ,
        UnimodularOnWindow (Matrix.of B_pre)ᵀ (Matrix.of B_any)ᵀ a0 c0 →
        (Matrix.of B_any).det ≠ 0 →
        gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (tr.getM l a0) * gsSqQ B_any a0 (by omega))

/-- Existential phased invariant passed to `RiscvChallenge.certificate_of_aeps_phased`. -/
def AepsPhaseInv {k : ℕ} (ops : List AepsOp) (B : Fin k → Fin k → ℤ) : Prop :=
  ∃ tr : PhaseTrack, trackOpsOk tr ops = true ∧ BasisPhaseInv tr B

/-- Initial `AepsPhaseInv` at the start of `schedOps k` (`25 ≤ k ≤ 32`). -/
theorem aeps_phase_init {k : ℕ} (hk25 : 25 ≤ k) (hk32 : k ≤ 32)
    (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 53) :
    AepsPhaseInv (schedOps k) B := by
  refine ⟨initTrack k, trackOpsOk_dim33 k hk25 hk32, ?_⟩
  refine
    { hk := rfl
      hcleanHi_le := le_rfl
      hdet := hdet
      hgs := fun t ht => (gsSqQ_le_rowSqQ B hdet ht).trans (hrows t ht)
      hrow_clean := fun r hr _ _ => (hrows r hr).trans (by norm_num)
      hred := fun r hr => by simp [initTrack] at hr
      hM := fun h => by simp [initTrack] at h
      hse := fun h => by simp [initTrack] at h
      hdirty := fun _ _ h => by simp [initTrack] at h
      hdirty_se := fun _ _ h => by simp [initTrack] at h
      hlastLll := fun _ _ h => by simp [initTrack] at h }

/-- Helper: `PrimalEuclidColBnd` 3rd-branch nonemptiness of `x` on `[i, c)`:
whenever `B' i ≠ B_orig i` and `B' i ≠ B_orig (i - 1)`, `∃ t ∈ [i, c), x t ≠ 0`. -/
theorem primal_colBnd_exists_nz_tail {k p c : ℕ} (hck : c ≤ k)
    (B_orig : Fin k → Fin k → ℤ) (x_orig : ℕ → ℤ)
    {j : ℕ} (hjc : j < c) {B B' : Fin k → Fin k → ℤ} {x : ℕ → ℤ}
    (hc : PrimalEuclidColBnd k p j B B' x)
    (hpre_B : ∀ r (hr : r < k), p ≤ r → r < j → B ⟨r, hr⟩ = B_orig ⟨r, hr⟩)
    (hpre_x : ∀ t, p ≤ t → t < j → x t = x_orig t)
    (hxj_nz : x j ≠ 0 → ∃ t ∈ Finset.Ico j c, x_orig t ≠ 0)
    (hrun0 : x j = 0 → B ⟨j, by omega⟩ = B_orig ⟨j, by omega⟩) :
    ∀ i (hpi : p < i) (hij : i ≤ j),
      (∀ col, B' ⟨i, by omega⟩ col = B_orig ⟨i, by omega⟩ col) ∨
      (∀ col, B' ⟨i, by omega⟩ col = B_orig ⟨i - 1, by omega⟩ col) ∨
      ∃ t ∈ Finset.Ico i c, x_orig t ≠ 0 := by
  induction hc with
  | base _ _ => intro i hpi hij; omega
  | @step j haj hjk B B' x x' U1 hU1 g1 hinv hgcd hw0 hu0 hnz hzero_j hx'_eq hx'_oth hrest ih =>
    have hpre_B' : ∀ r (hr : r < k), p ≤ r → r < j - 1 → rowTr B U1 ⟨r, hr⟩ = B_orig ⟨r, hr⟩ := by
      intro r hr hpr hrj
      have hfix : rowTr B U1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
        funext col; simp only [rowTr]; rw [Finset.sum_eq_single ⟨r, hr⟩]
        · rw [hU1.id_outside ⟨r, hr⟩ (by dsimp only; omega) ⟨r, hr⟩, if_pos rfl, one_mul]
        · intro t _ hne; rw [hU1.id_outside ⟨r, hr⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hfix.trans (hpre_B r hr hpr (by omega))
    have hpre_x' : ∀ t, p ≤ t → t < j - 1 → x' t = x_orig t := fun t h1 h2 =>
      (hx'_oth t h1 h2).trans (hpre_x t h1 (by omega))
    have hxj'_nz : x' (j - 1) ≠ 0 → ∃ t ∈ Finset.Ico (j - 1) c, x_orig t ≠ 0 := by
      intro hne
      by_cases hxj0 : x j = 0
      · refine ⟨j - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
        rw [← hpre_x (j - 1) (by omega) (by omega)]
        intro h0; rw [hx'_eq] at hne
        have hgcd0 : g1.natAbs = 0 := by rw [hgcd, h0, hxj0]; rfl
        exact hne (Int.natAbs_eq_zero.mp hgcd0)
      · obtain ⟨t, ht, hxt⟩ := hxj_nz hxj0
        exact ⟨t, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp ht).1; omega, (Finset.mem_Ico.mp ht).2⟩, hxt⟩
    have hrun0' : x' (j - 1) = 0 → rowTr B U1 ⟨j - 1, by omega⟩ = B_orig ⟨j - 1, by omega⟩ := by
      intro hg0; rw [hx'_eq] at hg0
      have hgcd0 : Nat.gcd (x (j - 1)).natAbs (x j).natAbs = 0 := by rw [← hgcd, hg0]; rfl
      have hxj0 : x j = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hgcd0)
      rw [hw0 hxj0, rowTr_one_eq]; exact hpre_B (j - 1) (by omega) (by omega) (by omega)
    intro i hpi hij
    by_cases hlt : i ≤ j - 1
    · exact ih (by omega) hpre_B' hpre_x' hxj'_nz hrun0' i hpi hlt
    · have hij_eq : i = j := by omega
      subst i
      have hB'_j : B' ⟨j, hjk⟩ = rowTr B U1 ⟨j, hjk⟩ :=
        PrimalEuclidColBnd.row_gt_eq hrest hjk (by omega)
      rw [hB'_j]
      by_cases hxj : x j = 0
      · left; intro col; rw [hw0 hxj, rowTr_one_eq, hrun0 hxj]
      · right; right; exact hxj_nz hxj

/-- `UnimodularOnWindow B0ᵀ B'ᵀ a c` preserves `gsSqQ` identically at every index `t < a` or `c ≤ t`. -/
theorem gsSqQ_eq_of_unimod_out {k a c t : ℕ} {B0 B' : Fin k → Fin k → ℤ}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (ht : t < k) (hout : t < a ∨ c ≤ t)
    (hunim : UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B')ᵀ a c) :
    gsSqQ B' t ht = gsSqQ B0 t ht := by
  have hfr0 : FullRank (Matrix.of B0)ᵀ := by
    unfold FullRank; rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr (by rwa [Matrix.det_transpose])
  have hfr' : FullRank (Matrix.of B')ᵀ := by
    unfold FullRank; rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr (by rwa [Matrix.det_transpose])
  have hsq : ∀ (M : Matrix (Fin k) (Fin k) ℤ), FullRank M →
      (gsNormSq M ⟨t, ht⟩ : ℝ) = (prefixDet M (t + 1) (by omega) / prefixDet M t (by omega)) ^ 2 := fun M hfr => by
    rw [div_pow, prefixDet_sq_eq_prod_gsNormSq M hfr (t + 1) (by omega),
        prefixDet_sq_eq_prod_gsNormSq M hfr t (by omega), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpos : (0 : ℝ) < ∏ j : Fin t, (gsNormSq M ⟨j.val, by omega⟩ : ℝ) := by
      rw [← prefixDet_sq_eq_prod_gsNormSq M hfr t (by omega)]
      exact pow_pos (prefixDet_pos M hfr t (by omega)) 2
    rw [mul_div_cancel_left₀ _ hpos.ne']
  have hR : (gsSqQ B' t ht : ℝ) = (gsSqQ B0 t ht : ℝ) := by
    rw [← gsNormSq_transpose_eq B' hdet' ⟨t, ht⟩, ← gsNormSq_transpose_eq B0 hdet0 ⟨t, ht⟩,
        hsq _ hfr', hsq _ hfr0]
    rcases hout with hlt | hge
    · rw [hunim.prefixDet_eq_of_le (by omega) (by omega), hunim.prefixDet_eq_of_le (by omega) (by omega)]
    · rw [hunim.prefixDet_eq_of_ge (by omega) (by omega), hunim.prefixDet_eq_of_ge (by omega) hge]
  exact_mod_cast hR

theorem primal_combo_gsSqQ_le {k a j c : ℕ}
    (B_orig B1 : Fin k → Fin k → ℤ) (x : ℕ → ℤ) (g : ℤ)
    (hdet0 : (Matrix.of B_orig).det ≠ 0) (hdet1 : (Matrix.of B1).det ≠ 0)
    (haj : a ≤ j) (hjc : j < c) (hck : c ≤ k)
    (hpre : ∀ r (hr : r < k), r < j → B1 ⟨r, hr⟩ = B_orig ⟨r, hr⟩)
    (hcombo : ∀ col : Fin k, g * B1 ⟨j, by omega⟩ col =
      ∑ t ∈ Finset.Ico j c, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0)
    (hg_ne : g ≠ 0) :
    gsSqQ B1 j (by omega) ≤ primalSqNormQ B_orig a c x := by
  have hjk : j < k := by omega
  have hmono : primalSqNormQ B_orig j c x ≤ primalSqNormQ B_orig a c x := by
    unfold primalSqNormQ
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left haj) fun l hl _ =>
      mul_nonneg (gsSqN_pos B_orig hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 hck)).le (sq_nonneg _)
  have hle_j : gsSqQ B1 j hjk ≤ primalSqNormQ B_orig j c x := by
    have hw_eq : (fun col : Fin k => ∑ t ∈ Finset.Ico j c, if h : t < k then (x t : ℚ) * (B_orig ⟨t, h⟩ col : ℚ) else 0) =
        fun col : Fin k => (g : ℚ) * (B1 ⟨j, hjk⟩ col : ℚ) := by
      funext col; have h := hcombo col
      have hQ : ((g * B1 ⟨j, hjk⟩ col : ℤ) : ℚ) =
          ((∑ t ∈ Finset.Ico j c, if h : t < k then x t * B_orig ⟨t, h⟩ col else 0 : ℤ) : ℚ) := by exact_mod_cast h
      rw [Int.cast_mul, Int.cast_sum] at hQ
      rw [hQ]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    have hperp : projPerp B_orig j (by omega) (fun col => (g : ℚ) * (B1 ⟨j, hjk⟩ col : ℚ)) =
        fun col => (g : ℚ) * bStar B1 j hjk col := by
      rw [← projPerp_eq_of_prefix_eq B_orig B1 (by omega) (fun r hr => hpre r (by omega) hr)]
      funext col; unfold projPerp
      have hdot_g : ∀ l : Fin j,
          (gsDot (fun c => (g : ℚ) * (B1 ⟨j, hjk⟩ c : ℚ)) (bStar B1 l.val (by omega)) /
            gsSqQ B1 l.val (by omega)) * bStar B1 l.val (by omega) col =
          (g : ℚ) * gsMuQ B1 j l.val hjk (by omega) * bStar B1 l.val (by omega) col := by
        intro l
        have h1 : gsDot (fun c => (g : ℚ) * (B1 ⟨j, hjk⟩ c : ℚ)) (bStar B1 l.val (by omega)) =
            (g : ℚ) * gsDot (fun c => (B1 ⟨j, hjk⟩ c : ℚ)) (bStar B1 l.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, mul_div_assoc]; rfl
      simp_rw [hdot_g]
      rw [row_eq_bStar_sum_Ico B1 hjk col, mul_add]
      have hfac : ∑ l : Fin j, (g : ℚ) * gsMuQ B1 j l.val hjk (by omega) * bStar B1 l.val (by omega) col =
          (g : ℚ) * ∑ l : Fin j, gsMuQ B1 j l.val hjk (by omega) * bStar B1 l.val (by omega) col := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hfac]; ring
    rw [primalSqNormQ_eq_projPerp_sq B_orig hdet0 (by omega) hck x, hw_eq, hperp]
    have hdot_sq : gsDot (fun col => (g : ℚ) * bStar B1 j hjk col) (fun col => (g : ℚ) * bStar B1 j hjk col) =
        (g : ℚ) ^ 2 * gsSqQ B1 j hjk := by
      unfold gsSqQ; unfold gsDot; dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
    rw [hdot_sq]
    have hg1 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
      have : (1 : ℤ) ≤ |g| := Int.one_le_abs hg_ne
      have h1 : (1 : ℚ) ≤ |(g : ℚ)| := by exact_mod_cast this
      have h2 := pow_le_pow_left₀ (by norm_num) h1 2
      rwa [sq_abs, one_pow] at h2
    exact le_mul_of_one_le_left (gsSqQ_pos B1 hdet1 hjk).le hg1
  exact hle_j.trans hmono

theorem primal_adj2_gsSqQ_j_le {k : ℕ} (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {U1 : Matrix (Fin k) (Fin k) ℤ} (hU1 : IsWindowUnimodular k (j - 1) (j + 1) U1)
    {u w g1 : ℤ} (hg1 : g1 ≠ 0)
    (hinv : ∀ col : Fin k,
      g1 * rowTr B U1 ⟨j - 1, by omega⟩ col =
        u * B ⟨j - 1, by omega⟩ col + w * B ⟨j, hjk⟩ col)
    (hgcd : g1.natAbs = Nat.gcd u.natAbs w.natAbs)
    {M_gs : ℚ}
    (hgs_j1 : gsSqQ B (j - 1) (by omega) ≤ M_gs)
    (hgs_j : gsSqQ B j hjk ≤ M_gs) :
    gsSqQ (rowTr B U1) j hjk ≤ M_gs := by
  let B1 := rowTr B U1
  have hdet1 : (Matrix.of B1).det ≠ 0 := det_rowTr_ne B hU1 hdet
  have hj1k : j - 1 < k := by omega
  have hg1Q : (g1 : ℚ) ≠ 0 := by exact_mod_cast hg1
  have hpre : ∀ i (hi : i < j - 1), B1 ⟨i, by omega⟩ = B ⟨i, by omega⟩ := by
    intro i hi; funext col; simp only [B1, rowTr]; rw [Finset.sum_eq_single ⟨i, by omega⟩]
    · rw [hU1.id_outside ⟨i, by omega⟩ (by dsimp only; omega) ⟨i, by omega⟩, if_pos rfl, one_mul]
    · intro t _ ht; rw [hU1.id_outside ⟨i, by omega⟩ (by dsimp only; omega) t, if_neg ht, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : gsSqQ B1 (j - 1) hj1k * gsSqQ B1 j hjk = gsSqQ B (j - 1) hj1k * gsSqQ B j hjk := by
    have hU1' : IsWindowUnimodular k (j - 1) ((j - 1) + 2) U1 := by rwa [show (j - 1) + 2 = j + 1 by omega]
    simpa only [B1, show (j - 1) + 1 = j by omega] using gsSqQ_rowTr_adj2_mul B hdet (j := j - 1) (by omega) hU1'
  have hdot_reduce : ∀ p (hp : p < k), j - 1 ≤ p →
      gsDot (bStar B1 (j - 1) hj1k) (bStar B p hp) =
        gsDot (fun col => (B1 ⟨j - 1, hj1k⟩ col : ℚ)) (bStar B p hp) := by
    intro p hp hjp
    have hsum0 : ∑ col : Fin k, (∑ l : Fin (j - 1), gsMuQ B1 (j - 1) l.val hj1k (by omega) *
        bStar B1 l.val (by omega) col) * bStar B p hp col = 0 := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hfac : ∑ col : Fin k, gsMuQ B1 (j - 1) l.val hj1k (by omega) *
          bStar B1 l.val (by omega) col * bStar B p hp col =
          gsMuQ B1 (j - 1) l.val hj1k (by omega) * gsDot (bStar B1 l.val (by omega)) (bStar B p hp) := by
        unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
      rw [hfac, bStar_eq_of_prefix_eq B B1 (by omega) hpre l.val l.isLt,
          gsDot_comm, (bStar_props B hdet p hp).1 l.val (by omega), mul_zero]
    unfold gsDot
    have hexp : ∑ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B p hp col =
        ∑ col : Fin k, bStar B1 (j - 1) hj1k col * bStar B p hp col +
        ∑ col : Fin k, (∑ l : Fin (j - 1), gsMuQ B1 (j - 1) l.val hj1k (by omega) *
          bStar B1 l.val (by omega) col) * bStar B p hp col := by
      simp_rw [row_eq_bStar_sum_Ico B1 hj1k, add_mul, Finset.sum_add_distrib]
    linarith
  have hB1_dot : ∀ p (hp : p < k),
      (g1 : ℚ) * gsDot (fun col => (B1 ⟨j - 1, hj1k⟩ col : ℚ)) (bStar B p hp) =
        (u : ℚ) * gsDot (fun col => (B ⟨j - 1, hj1k⟩ col : ℚ)) (bStar B p hp) +
        (w : ℚ) * gsDot (fun col => (B ⟨j, hjk⟩ col : ℚ)) (bStar B p hp) := by
    intro p hp; unfold gsDot; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ => ?_
    have hQ : (g1 : ℚ) * (B1 ⟨j - 1, hj1k⟩ col : ℚ) =
        (u : ℚ) * (B ⟨j - 1, hj1k⟩ col : ℚ) + (w : ℚ) * (B ⟨j, hjk⟩ col : ℚ) := by exact_mod_cast hinv col
    linear_combination bStar B p hp col * hQ
  have hpos1 := gsSqQ_pos B1 hdet1 hj1k
  have hpos_j1 := gsSqQ_pos B hdet hj1k
  have hpos_j := gsSqQ_pos B hdet hjk
  by_cases hw0 : w = 0
  · have hdot : (g1 : ℚ) * gsDot (bStar B1 (j - 1) hj1k) (bStar B (j - 1) hj1k) =
        (u : ℚ) * gsSqQ B (j - 1) hj1k := by
      rw [hdot_reduce (j - 1) hj1k le_rfl, hB1_dot (j - 1) hj1k, hw0, Int.cast_zero, zero_mul, add_zero,
          gsDot_row_bStar_self B hdet hj1k]
    have hgu : g1.natAbs = u.natAbs := by rw [hgcd, hw0]; simp
    have hsq_eq : (g1 : ℚ) ^ 2 = (u : ℚ) ^ 2 := by
      rw [← natAbs_sq_eq_sq_q g1, ← natAbs_sq_eq_sq_q u, hgu]
    have hcs := Gen.gsDot_sq_le (bStar B1 (j - 1) hj1k) (bStar B (j - 1) hj1k)
    have hcs' : (g1 : ℚ) ^ 2 * (gsDot (bStar B1 (j - 1) hj1k) (bStar B (j - 1) hj1k)) ^ 2 ≤
        (g1 : ℚ) ^ 2 * (gsSqQ B1 (j - 1) hj1k * gsSqQ B (j - 1) hj1k) :=
      mul_le_mul_of_nonneg_left (by simpa only [gsSqQ] using hcs) (sq_nonneg _)
    rw [← mul_pow, hdot, mul_pow, ← hsq_eq] at hcs'
    have hg2 : (0 : ℚ) < (g1 : ℚ) ^ 2 := sq_pos_of_ne_zero hg1Q
    have hcs'' : gsSqQ B (j - 1) hj1k ^ 2 ≤ gsSqQ B1 (j - 1) hj1k * gsSqQ B (j - 1) hj1k :=
      le_of_mul_le_mul_left hcs' hg2
    have hge : gsSqQ B (j - 1) hj1k ≤ gsSqQ B1 (j - 1) hj1k := by nlinarith
    nlinarith
  · have hdot : (g1 : ℚ) * gsDot (bStar B1 (j - 1) hj1k) (bStar B j hjk) =
        (w : ℚ) * gsSqQ B j hjk := by
      rw [hdot_reduce j hjk (by omega), hB1_dot j hjk,
          gsDot_row_bStar_eq_zero_of_lt B hdet hj1k hjk (by omega), mul_zero, zero_add,
          gsDot_row_bStar_self B hdet hjk]
    have hgw : g1.natAbs ≤ w.natAbs := by
      rw [hgcd]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hw0)) (Nat.gcd_dvd_right _ _)
    have hsq_le : (g1 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by
      rw [← natAbs_sq_eq_sq_q g1, ← natAbs_sq_eq_sq_q w]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hgw) 2
    have hcs := Gen.gsDot_sq_le (bStar B1 (j - 1) hj1k) (bStar B j hjk)
    have hcs' : (g1 : ℚ) ^ 2 * (gsDot (bStar B1 (j - 1) hj1k) (bStar B j hjk)) ^ 2 ≤
        (g1 : ℚ) ^ 2 * (gsSqQ B1 (j - 1) hj1k * gsSqQ B j hjk) :=
      mul_le_mul_of_nonneg_left (by simpa only [gsSqQ] using hcs) (sq_nonneg _)
    rw [← mul_pow, hdot, mul_pow] at hcs'
    have hg2 : (0 : ℚ) < (g1 : ℚ) ^ 2 := sq_pos_of_ne_zero hg1Q
    have hcs1 : (g1 : ℚ) ^ 2 * gsSqQ B j hjk ^ 2 ≤ (g1 : ℚ) ^ 2 * (gsSqQ B1 (j - 1) hj1k * gsSqQ B j hjk) :=
      (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)).trans hcs'
    have hcs'' : gsSqQ B j hjk ^ 2 ≤ gsSqQ B1 (j - 1) hj1k * gsSqQ B j hjk :=
      le_of_mul_le_mul_left hcs1 hg2
    have hge : gsSqQ B j hjk ≤ gsSqQ B1 (j - 1) hj1k := by nlinarith
    nlinarith

/-- Windowed 0-bit-growth primal Euclid bound: `IsPrimalEuclidChain k a (c - 1) B0 B' x`
preserves any upper bound `M_win` on `gsSqQ` over `[a, c)` whenever `primalSqNormQ B0 a c x ≤ M_win`. -/
theorem primal_euclid_gsSqQ_window_aux {k a c : ℕ}
    (B_orig B0 B' : Fin k → Fin k → ℤ) (x_orig x : ℕ → ℤ)
    (hdet_orig : (Matrix.of B_orig).det ≠ 0) (hdet0 : (Matrix.of B0).det ≠ 0)
    {j : ℕ} (haj : a ≤ j) (hjc : j < c) (hck : c ≤ k)
    (hpre_B : ∀ r (hr : r < k), r < j → B0 ⟨r, hr⟩ = B_orig ⟨r, hr⟩)
    (hpre_x : ∀ t, a ≤ t → t < j → x t = x_orig t)
    (hcombo : ∀ col : Fin k, x j * B0 ⟨j, by omega⟩ col =
      ∑ t ∈ Finset.Ico j c, if h : t < k then x_orig t * B_orig ⟨t, h⟩ col else 0)
    {M_win : ℚ}
    (hgs0 : ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ B0 t ht ≤ M_win)
    (hpr : primalSqNormQ B_orig a c x_orig ≤ M_win)
    (hc : IsPrimalEuclidChain k a j B0 B' x) :
    ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ B' t ht ≤ M_win := by
  induction hc with
  | base _ _ => exact hgs0
  | @step j' haj' hj'k B0 B' x x' U1 hU1 g1 hinv hgcd hw0 hx'_eq hx'_oth hrest ih =>
    have hdet1 : (Matrix.of (rowTr B0 U1)).det ≠ 0 := det_rowTr_ne B0 hU1 hdet0
    have hpre1 : ∀ r (hr : r < k), r < j' - 1 → rowTr B0 U1 ⟨r, hr⟩ = B_orig ⟨r, hr⟩ := by
      intro r hr hlt
      have hfix : rowTr B0 U1 ⟨r, hr⟩ = B0 ⟨r, hr⟩ := by
        funext col; simp only [rowTr]; rw [Finset.sum_eq_single ⟨r, hr⟩]
        · rw [hU1.id_outside ⟨r, hr⟩ (by dsimp only; omega) ⟨r, hr⟩, if_pos rfl, one_mul]
        · intro t _ hne; rw [hU1.id_outside ⟨r, hr⟩ (by dsimp only; omega) t, if_neg hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hfix.trans (hpre_B r hr (by omega))
    have hx1_pre : ∀ t, a ≤ t → t < j' - 1 → x' t = x_orig t := fun t h1 h2 =>
      (hx'_oth t h1 h2).trans (hpre_x t h1 (by omega))
    have hcombo1 : ∀ col : Fin k, x' (j' - 1) * rowTr B0 U1 ⟨j' - 1, by omega⟩ col =
        ∑ t ∈ Finset.Ico (j' - 1) c, if h : t < k then x_orig t * B_orig ⟨t, h⟩ col else 0 := by
      intro col
      rw [hx'_eq, hinv col, hpre_x (j' - 1) (by omega) (by omega), hpre_B (j' - 1) (by omega) (by omega),
          hcombo col, Finset.sum_eq_sum_Ico_succ_bot (by omega : j' - 1 < c)]
      simp only [dif_pos (by omega : j' - 1 < k), show j' - 1 + 1 = j' by omega]
    have hgs1 : ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (rowTr B0 U1) t ht ≤ M_win := by
      intro t ht ht1 ht2
      by_cases hout : t < j' - 1 ∨ j' + 1 ≤ t
      · have heq := gsSqQ_eq_of_unimod_out hdet0 hdet1 ht hout
          ⟨U1, hU1, by
            ext r col; simp only [rowTr, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
        rw [heq]; exact hgs0 t ht ht1 ht2
      · by_cases hjm1 : t = j' - 1
        · subst t
          by_cases hg1_0 : g1 = 0
          · rw [hw0 hg1_0, rowTr_one_eq]; exact hgs0 (j' - 1) ht ht1 ht2
          · exact (primal_combo_gsSqQ_le B_orig (rowTr B0 U1) x_orig g1 hdet_orig hdet1 (by omega) (by omega) hck
              hpre1 (by intro col; rw [← hx'_eq]; exact hcombo1 col) hg1_0).trans hpr
        · have hteq : t = j' := by omega
          subst t
          by_cases hg1_0 : g1 = 0
          · rw [hw0 hg1_0, rowTr_one_eq]; exact hgs0 j' ht ht1 ht2
          · exact primal_adj2_gsSqQ_j_le B0 hdet0 (by omega) hj'k hU1 hg1_0 hinv hgcd
              (hgs0 (j' - 1) (by omega) (by omega) (by omega)) (hgs0 j' hj'k ht1 ht2)
    exact ih hdet1 (by omega) (by omega) hpre1 hx1_pre hcombo1 hgs1

theorem primal_euclid_gsSqQ_window_le {k a c : ℕ} (B0 B' : Fin k → Fin k → ℤ) (x : ℕ → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hac : a < c) (hck : c ≤ k)
    {M_win : ℚ}
    (hgs0 : ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ B0 t ht ≤ M_win)
    (hpr : primalSqNormQ B0 a c x ≤ M_win)
    (hc : IsPrimalEuclidChain k a (c - 1) B0 B' x) :
    ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ B' t ht ≤ M_win := by
  refine primal_euclid_gsSqQ_window_aux B0 B0 B' x x hdet0 hdet0 (by omega) (by omega) hck
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun col => ?_) hgs0 hpr hc
  have hico : Finset.Ico (c - 1) c = {c - 1} := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hico, Finset.sum_singleton, dif_pos (by omega)]


end Dim33PhasedClosure

end HermiteSVP.AepsDim33Wire
