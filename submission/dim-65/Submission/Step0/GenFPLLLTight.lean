import Submission.Step0.GenFPLLLLoopMath

/-!
# Tight Fixed-Point Cholesky Error Bounds for Step 0 `S8` (`GenFPLLLTight`)

Non-breaking tight companion to `FPCholeskyInvGen` / `srLoopFn_sound_gen` for `alpha = 136/100`
(`B = 37/10`, `R = 73/100`, `M = 27/20`, `B_ur = 9/2`), saving **`76` bits** in `hP_unred`
(`6000 * G k * G_sqrt * (9/2)^k * S1 ≤ 2^384` vs `7000 * ... * 10^k * S1 ≤ 2^384`):
- Covers `G_hi = 2^50, G_sqrt = 2^25, k ≤ 65, S1 = 2^154` (**`gsSqQ ≤ 2^301`**!) with zero
  RV64IM instruction changes and zero edits to `FPCholeskyInvGen` or any existing caller!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

-- =====================================================================
-- Section 1: `FPCholeskyInvTight` (`B = 37/10`, `M = 27/20`) & `toGen`
-- =====================================================================

/-- Tight shifted + gap-weighted static Cholesky invariant (`B = 37/10`, `R = 73/100`, `M = 27/20`). -/
structure FPCholeskyInvTight {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (D : Nat → Int) (i P sh2 : Nat) (alpha : ℚ) (G : Nat → ℚ) : Prop where
  hi : i ≤ k
  hdet : (Matrix.of B).det ≠ 0
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 136 / 100
  hG_ge1 : ∀ a, 1 ≤ G a
  hG_le : ∀ a, a ≤ k → G a ≤ G k
  hG_big : G k * (37 / 10 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P
  hlow0 : (hi0 : 0 < i) → (1 : ℚ) ≤ G 0 * gsSqS B 0 (lt_of_lt_of_le hi0 hi) sh2
  hD0_exact : (hi0 : 0 < i) → (D 0 : ℚ) / (2 : ℚ) ^ P = gsSqS B 0 (lt_of_lt_of_le hi0 hi) sh2
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000
  hlov : ∀ a (ha : a + 1 < i),
    gsSqS B a (by omega) sh2 * G a ≤ alpha * gsSqS B (a + 1) (by omega) sh2 * G (a + 1)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqS B a (by omega) sh2| ≤
      (G a * (37 / 10 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqS B a (by omega) sh2
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤
      (27 / 20 : ℚ) * (G b * (37 / 10 : ℚ) ^ b / (2 : ℚ) ^ P)
  hMU0_err : ∀ a (ha : a < i) (ha0 : 0 < a),
    |(MU a 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B a 0 (by omega) (by omega)| ≤ 1 / (2 : ℚ) ^ P

/-- Forgetful weakening from `FPCholeskyInvTight` to `FPCholeskyInvGen`. -/
theorem FPCholeskyInvTight.toGen {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (h : FPCholeskyInvTight B MU D i P sh2 alpha G)
    (hmono : ∀ a b, a ≤ b → G a ≤ G b)
    (hbig8 : G k * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P) :
    FPCholeskyInvGen B MU D i P sh2 alpha G where
  hi := h.hi
  hdet := h.hdet
  halpha_ge := h.halpha_ge
  halpha_le := h.halpha_le.trans (by norm_num)
  hG_ge1 := h.hG_ge1
  hG_mono := hmono
  hG_big := hbig8
  hlow0 := h.hlow0
  hmu := h.hmu
  hlov := h.hlov
  hD_err := fun a ha => by
    have hik := h.hi
    exact (h.hD_err a ha).trans <|
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) a)
            (by linarith only [h.hG_ge1 a])) (by positivity))
        (gsSqS_pos B h.hdet (by omega) sh2).le
  hMU_err := fun a b ha hb => (h.hMU_err a b ha hb).trans <|
    mul_le_mul (by norm_num : (27 / 20 : ℚ) ≤ 4)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) b)
          (by linarith only [h.hG_ge1 b])) (by positivity))
      (div_nonneg (mul_nonneg (by linarith only [h.hG_ge1 b]) (by positivity)) (by positivity))
      (by norm_num)

/-- Trivial empty `FPCholeskyInvTight` at `i = 0`. -/
theorem fpCholeskyInvTight_zero {k P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hdet : (Matrix.of B).det ≠ 0) (ha1 : 1 ≤ alpha) (ha2 : alpha ≤ 136 / 100)
    (hG1 : ∀ a, 1 ≤ G a) (hGm : ∀ a b, a ≤ b → G a ≤ G b)
    (hbig : G k * (37 / 10 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P) :
    FPCholeskyInvTight B MU D 0 P sh2 alpha G where
  hi := Nat.zero_le k
  hdet := hdet
  halpha_ge := ha1
  halpha_le := ha2
  hG_ge1 := hG1
  hG_le := fun a _ => hGm a k (by omega)
  hG_big := hbig
  hlow0 := fun h => absurd h (Nat.not_lt_zero _)
  hD0_exact := fun h => absurd h (Nat.not_lt_zero _)
  hmu := fun _ _ h => absurd h (Nat.not_lt_zero _)
  hlov := fun _ h => absurd h (Nat.not_lt_zero _)
  hD_err := fun _ h => absurd h (Nat.not_lt_zero _)
  hMU_err := fun _ _ h => absurd h (Nat.not_lt_zero _)
  hMU0_err := fun _ h => absurd h (Nat.not_lt_zero _)

private theorem t_gen_ratio {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G) {a b : Nat} (hab : a ≤ b) (hbi : b < i) :
    gsSqS B a (lt_of_le_of_lt hab (lt_of_lt_of_le hbi inv.hi)) sh2 * G a ≤
      alpha ^ (b - a) * (gsSqS B b (lt_of_lt_of_le hbi inv.hi) sh2 * G b) := by
  have hik := inv.hi
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp only [Nat.sub_self, pow_zero, one_mul, le_refl]
  | succ b ih =>
    by_cases hab' : a ≤ b
    · have h1 := ih hab' (by omega)
      have h2 := inv.hlov b (by omega)
      have hp : alpha ^ (b + 1 - a) = alpha ^ (b - a) * alpha := by
        rw [show b + 1 - a = (b - a) + 1 by omega, pow_succ]
      rw [hp]
      calc gsSqS B a (by omega) sh2 * G a
          ≤ alpha ^ (b - a) * (gsSqS B b (by omega) sh2 * G b) := h1
        _ ≤ alpha ^ (b - a) * (alpha * gsSqS B (b + 1) (by omega) sh2 * G (b + 1)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith only [inv.halpha_ge]) _)
        _ = alpha ^ (b - a) * alpha * (gsSqS B (b + 1) (by omega) sh2 * G (b + 1)) := by ring
    · have heq : a = b + 1 := by omega
      subst heq; simp only [Nat.sub_self, pow_zero, one_mul, le_refl]

private theorem t_gen_lower {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G) {j : Nat} (hj : j < i) :
    (1 : ℚ) ≤ alpha ^ j * (gsSqS B j (lt_of_lt_of_le hj inv.hi) sh2 * G j) := by
  have h1 := inv.hlow0 (by omega)
  have h2 := t_gen_ratio inv (Nat.zero_le j) hj
  rw [Nat.sub_zero] at h2
  linarith only [h1, h2]

private theorem t_gen_D_pos {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G) {j : Nat} (hj : j < i) :
    (9999 / 10000 : ℚ) * gsSqS B j (lt_of_lt_of_le hj inv.hi) sh2 ≤ (D j : ℚ) / (2 : ℚ) ^ P ∧
    0 < D j := by
  have hik := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hgs_p := gsSqS_pos B inv.hdet (by omega : j < k) sh2
  have hsm : G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hP_pos (by norm_num)]
    have hmul : G j * (37 / 10 : ℚ) ^ j ≤ G k * (37 / 10 : ℚ) ^ k :=
      mul_le_mul (inv.hG_le j (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [inv.hG_ge1 k])
    linarith only [hmul, inv.hG_big]
  have hab := abs_le.mp ((inv.hD_err j hj).trans (mul_le_mul_of_nonneg_right hsm hgs_p.le))
  have hlo : (9999 / 10000 : ℚ) * gsSqS B j (by omega) sh2 ≤ (D j : ℚ) / (2 : ℚ) ^ P := by
    linarith only [hab.1]
  have hposQ : (0 : ℚ) < (D j : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
  exact ⟨hlo, by exact_mod_cast hposQ⟩

theorem t_gen_gsRS_abs_le {k i j P sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G)
    (hi : i < k) (hj : j < i) (hS1 : 0 ≤ S1) (hGsq_nn : 0 ≤ G_sqrt)
    (hGsq : G j ≤ G_sqrt ^ 2) (hrow : rowSqS B i hi sh2 ≤ S1 ^ 2) :
    |gsRS B i j hi (lt_trans hj hi) sh2| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ j * gsSqS B j (lt_trans hj hi) sh2 := by
  have hik := inv.hi
  have hgs_p := gsSqS_pos B inv.hdet (lt_trans hj hi) sh2
  have hlow := t_gen_lower inv hj
  have hα_sq : alpha ^ j ≤ ((6 / 5 : ℚ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    exact pow_le_pow_left₀ (by linarith only [inv.halpha_ge]) (by linarith only [inv.halpha_le] : alpha ≤ (6 / 5 : ℚ) ^ 2) j
  have h1_le : (1 : ℚ) ≤ G_sqrt ^ 2 * ((6 / 5 : ℚ) ^ j) ^ 2 * gsSqS B j (by omega) sh2 := by
    have hmul : alpha ^ j * (gsSqS B j (by omega) sh2 * G j) ≤
        ((6 / 5 : ℚ) ^ j) ^ 2 * (gsSqS B j (by omega) sh2 * G_sqrt ^ 2) :=
      mul_le_mul hα_sq (mul_le_mul_of_nonneg_left hGsq hgs_p.le)
        (mul_nonneg hgs_p.le (by linarith only [inv.hG_ge1 j])) (by positivity)
    linarith only [hlow, hmul]
  have hsq : |gsRS B i j hi (by omega) sh2| ^ 2 ≤ (S1 * G_sqrt * (6 / 5 : ℚ) ^ j * gsSqS B j (by omega) sh2) ^ 2 := by
    rw [sq_abs]
    calc gsRS B i j hi (by omega) sh2 ^ 2
        ≤ rowSqS B i hi sh2 * gsSqS B j (by omega) sh2 := gsRS_sq_le_rowSqS_mul_gsSqS B hi (by omega) sh2
      _ ≤ S1 ^ 2 * gsSqS B j (by omega) sh2 := mul_le_mul_of_nonneg_right hrow hgs_p.le
      _ = S1 ^ 2 * gsSqS B j (by omega) sh2 * 1 := (mul_one _).symm
      _ ≤ S1 ^ 2 * gsSqS B j (by omega) sh2 * (G_sqrt ^ 2 * ((6 / 5 : ℚ) ^ j) ^ 2 * gsSqS B j (by omega) sh2) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (S1 * G_sqrt * (6 / 5 : ℚ) ^ j * gsSqS B j (by omega) sh2) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

-- =====================================================================
-- Section 2: Geometric Sums (`B = 37/10`, `R = 73/100`, `B_ur = 9/2`)
-- =====================================================================

private theorem t_geom_inner (B a : ℚ) (hBa : a < B) (ha0 : 0 ≤ a) :
    ∀ j, 1 ≤ j →
      (B - a) * (∑ l ∈ Finset.Ico 1 j, B ^ l * a ^ (j - l)) ≤ a * (B ^ j - B * a ^ (j - 1)) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _
    by_cases hj0 : j = 0
    · subst hj0; rw [Finset.Ico_self, Finset.sum_empty, mul_zero, Nat.add_sub_cancel, pow_zero, mul_one, pow_one, sub_self, mul_zero]
    · have hj1 : 1 ≤ j := by omega
      have hsplit : ∑ l ∈ Finset.Ico 1 (j + 1), B ^ l * a ^ (j + 1 - l) =
          a * (∑ l ∈ Finset.Ico 1 j, B ^ l * a ^ (j - l)) + B ^ j * a := by
        rw [Finset.sum_Ico_succ_top hj1, show j + 1 - j = 1 by omega, pow_one, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun l hl => by
          have := (Finset.mem_Ico.mp hl).2
          rw [show j + 1 - l = (j - l) + 1 by omega, pow_succ]; ring
      rw [hsplit, mul_add]
      have hih := mul_le_mul_of_nonneg_left (ih hj1) ha0
      have hrew : (B - a) * (a * ∑ l ∈ Finset.Ico 1 j, B ^ l * a ^ (j - l)) =
          a * ((B - a) * ∑ l ∈ Finset.Ico 1 j, B ^ l * a ^ (j - l)) := by ring
      rw [hrew]
      have hstep : a * (a * (B ^ j - B * a ^ (j - 1))) + (B - a) * (B ^ j * a) =
          a * (B ^ (j + 1) - B * a ^ j) := by
        have h1 : a ^ j = a * a ^ (j - 1) := by conv_lhs => rw [show j = (j - 1) + 1 by omega]; rw [pow_succ']
        rw [pow_succ B j, h1]; ring
      exact (add_le_add hih le_rfl).trans_eq (by rw [Nat.add_sub_cancel]; exact hstep)

private theorem t_pow_gap_red (j : Nat) (hj : 6 ≤ j) :
    (1 + (j : ℚ)) * (136 / 100 : ℚ) ^ j ≤ (12 / 100 : ℚ) * (37 / 10 : ℚ) ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj6 : 6 ≤ j
    · have h1 := ih hj6
      have hstep : (1 + ((j + 1 : Nat) : ℚ)) * (136 / 100 : ℚ) ≤ (1 + (j : ℚ)) * (37 / 10 : ℚ) := by
        have h6 : (6 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj6
        push_cast; linarith only [h6]
      calc (1 + ((j + 1 : Nat) : ℚ)) * (136 / 100 : ℚ) ^ (j + 1)
          = ((1 + ((j + 1 : Nat) : ℚ)) * (136 / 100 : ℚ)) * (136 / 100 : ℚ) ^ j := by rw [pow_succ]; ring
        _ ≤ ((1 + (j : ℚ)) * (37 / 10 : ℚ)) * (136 / 100 : ℚ) ^ j :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (37 / 10 : ℚ) * ((1 + (j : ℚ)) * (136 / 100 : ℚ) ^ j) := by ring
        _ ≤ (37 / 10 : ℚ) * ((12 / 100 : ℚ) * (37 / 10 : ℚ) ^ j) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (12 / 100 : ℚ) * (37 / 10 : ℚ) ^ (j + 1) := by rw [pow_succ]; ring
    · have hj_eq : j + 1 = 6 := by omega
      rw [hj_eq]; norm_num

private theorem t_red_geom_sum_le {alpha : ℚ} (ha0 : 0 ≤ alpha) (ha : alpha ≤ 136 / 100)
    {j : Nat} (hj1 : 1 ≤ j) :
    (∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * alpha ^ (j - l)) +
      ((501 / 1000 : ℚ) + (j : ℚ)) * alpha ^ j ≤ (73 / 100 : ℚ) * (37 / 10 : ℚ) ^ j := by
  have hmono : (∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * alpha ^ (j - l)) +
        ((501 / 1000 : ℚ) + (j : ℚ)) * alpha ^ j ≤
      (∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l)) +
        ((501 / 1000 : ℚ) + (j : ℚ)) * (136 / 100 : ℚ) ^ j :=
    add_le_add (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha j) (by positivity))
  refine hmono.trans ?_
  by_cases hj6 : 6 ≤ j
  · have hsum_eq : ∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) =
        (104281 / 100000 : ℚ) * ∑ l ∈ Finset.Ico 1 j, (37 / 10 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have hgi := t_geom_inner (37 / 10) (136 / 100) (by norm_num) (by norm_num) j hj1
    have hsub_le : ∑ l ∈ Finset.Ico 1 j, (37 / 10 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) ≤
        (136 / 100 : ℚ) / (37 / 10 - 136 / 100) * (37 / 10 : ℚ) ^ j := by
      have hnn : (0 : ℚ) ≤ (136 / 100 : ℚ) * ((37 / 10 : ℚ) * (136 / 100 : ℚ) ^ (j - 1)) := by positivity
      have h1 : (37 / 10 - 136 / 100 : ℚ) * ∑ l ∈ Finset.Ico 1 j, (37 / 10 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) ≤
          (136 / 100 : ℚ) * (37 / 10 : ℚ) ^ j := by linarith only [hgi, hnn]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 37 / 10 - 136 / 100)]
      linarith only [h1]
    have hpart1 : ∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) ≤
        (61 / 100 : ℚ) * (37 / 10 : ℚ) ^ j := by
      rw [hsum_eq]
      have hcoeff : (104281 / 100000 : ℚ) * ((136 / 100 : ℚ) / (37 / 10 - 136 / 100)) ≤ 61 / 100 := by norm_num
      calc _ ≤ (104281 / 100000 : ℚ) * ((136 / 100 : ℚ) / (37 / 10 - 136 / 100) * (37 / 10 : ℚ) ^ j) :=
            mul_le_mul_of_nonneg_left hsub_le (by norm_num)
        _ = ((104281 / 100000 : ℚ) * ((136 / 100 : ℚ) / (37 / 10 - 136 / 100))) * (37 / 10 : ℚ) ^ j := by ring
        _ ≤ (61 / 100 : ℚ) * (37 / 10 : ℚ) ^ j := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hpart2 : ((501 / 1000 : ℚ) + (j : ℚ)) * (136 / 100 : ℚ) ^ j ≤ (12 / 100 : ℚ) * (37 / 10 : ℚ) ^ j :=
      (mul_le_mul_of_nonneg_right (by norm_num : (501 / 1000 : ℚ) + (j : ℚ) ≤ 1 + (j : ℚ)) (by positivity)).trans
        (t_pow_gap_red j hj6)
    linarith only [hpart1, hpart2]
  · interval_cases j <;> norm_num [Finset.sum_Ico_succ_top]

private theorem t_pow_gap_unred (j : Nat) (hj : 6 ≤ j) :
    (1 + (j : ℚ)) * (136 / 100 : ℚ) ^ j ≤ (19 / 100 : ℚ) * (9 / 2 : ℚ) ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj6 : 6 ≤ j
    · have h1 := ih hj6
      have hstep : (1 + ((j + 1 : Nat) : ℚ)) * (136 / 100 : ℚ) ≤ (1 + (j : ℚ)) * (9 / 2 : ℚ) := by
        have h6 : (6 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj6
        push_cast; linarith only [h6]
      calc (1 + ((j + 1 : Nat) : ℚ)) * (136 / 100 : ℚ) ^ (j + 1)
          = ((1 + ((j + 1 : Nat) : ℚ)) * (136 / 100 : ℚ)) * (136 / 100 : ℚ) ^ j := by rw [pow_succ]; ring
        _ ≤ ((1 + (j : ℚ)) * (9 / 2 : ℚ)) * (136 / 100 : ℚ) ^ j :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (9 / 2 : ℚ) * ((1 + (j : ℚ)) * (136 / 100 : ℚ) ^ j) := by ring
        _ ≤ (9 / 2 : ℚ) * ((19 / 100 : ℚ) * (9 / 2 : ℚ) ^ j) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (19 / 100 : ℚ) * (9 / 2 : ℚ) ^ (j + 1) := by rw [pow_succ]; ring
    · have hj_eq : j + 1 = 6 := by omega
      rw [hj_eq]; norm_num

private theorem t_unred_geom_sum_le {alpha : ℚ} (ha0 : 0 ≤ alpha) (ha : alpha ≤ 136 / 100)
    {j : Nat} (hj1 : 1 ≤ j) :
    (∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * alpha ^ (j - l)) +
      (1 + (j : ℚ)) * alpha ^ j ≤ (9 / 2 : ℚ) ^ j := by
  have hmono : (∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * alpha ^ (j - l)) +
        (1 + (j : ℚ)) * alpha ^ j ≤
      (∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l)) +
        (1 + (j : ℚ)) * (136 / 100 : ℚ) ^ j :=
    add_le_add (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha j) (by positivity))
  refine hmono.trans ?_
  by_cases hj6 : 6 ≤ j
  · have hsum_eq : ∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) =
        (1852 / 1000 : ℚ) * ∑ l ∈ Finset.Ico 1 j, (9 / 2 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have hgi := t_geom_inner (9 / 2) (136 / 100) (by norm_num) (by norm_num) j hj1
    have hsub_le : ∑ l ∈ Finset.Ico 1 j, (9 / 2 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) ≤
        (136 / 100 : ℚ) / (9 / 2 - 136 / 100) * (9 / 2 : ℚ) ^ j := by
      have hnn : (0 : ℚ) ≤ (136 / 100 : ℚ) * ((9 / 2 : ℚ) * (136 / 100 : ℚ) ^ (j - 1)) := by positivity
      have h1 : (9 / 2 - 136 / 100 : ℚ) * ∑ l ∈ Finset.Ico 1 j, (9 / 2 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) ≤
          (136 / 100 : ℚ) * (9 / 2 : ℚ) ^ j := by linarith only [hgi, hnn]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 9 / 2 - 136 / 100)]
      linarith only [h1]
    have hpart1 : ∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * (136 / 100 : ℚ) ^ (j - l) ≤
        (81 / 100 : ℚ) * (9 / 2 : ℚ) ^ j := by
      rw [hsum_eq]
      have hcoeff : (1852 / 1000 : ℚ) * ((136 / 100 : ℚ) / (9 / 2 - 136 / 100)) ≤ 81 / 100 := by norm_num
      calc _ ≤ (1852 / 1000 : ℚ) * ((136 / 100 : ℚ) / (9 / 2 - 136 / 100) * (9 / 2 : ℚ) ^ j) :=
            mul_le_mul_of_nonneg_left hsub_le (by norm_num)
        _ = ((1852 / 1000 : ℚ) * ((136 / 100 : ℚ) / (9 / 2 - 136 / 100))) * (9 / 2 : ℚ) ^ j := by ring
        _ ≤ (81 / 100 : ℚ) * (9 / 2 : ℚ) ^ j := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hpart2 := t_pow_gap_unred j hj6
    linarith only [hpart1, hpart2]
  · interval_cases j <;> norm_num [Finset.sum_Ico_succ_top]

-- =====================================================================
-- Section 3: Tight Reduced & Unreduced Cholesky Error Theorems
-- =====================================================================

private theorem t_int_div_err (a d : Int) (hd : 0 < d) :
    |((a / d : Int) : ℚ) - (a : ℚ) / (d : ℚ)| ≤ 1 := by
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdm := Int.mul_ediv_add_emod a d
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have hcast : (a : ℚ) = (a / d : Int) * (d : ℚ) + (a % d : Int) := by
    have h' : a = a / d * d + a % d := by rw [mul_comm _ d]; exact hdm.symm
    exact_mod_cast h'
  have hsub : ((a / d : Int) : ℚ) - (a : ℚ) / (d : ℚ) = -((a % d : Int) : ℚ) / (d : ℚ) := by
    rw [hcast]; field_simp [hdQ.ne']; ring
  rw [hsub, abs_div, abs_neg, abs_of_pos hdQ, abs_of_nonneg (by exact_mod_cast h0), div_le_one hdQ]
  exact_mod_cast h1.le

private theorem t_quot_err_tight {r_ex d_ex M eps : ℚ} {r_hat d_hat : Int} {P : Nat}
    (hd_pos : 0 < d_ex) (hdhat_pos : 0 < d_hat) (hD_low : (9999 / 10000 : ℚ) * d_ex ≤ (d_hat : ℚ) / (2 : ℚ) ^ P)
    (heps_nn : 0 ≤ eps)
    {cR : ℚ} (hcR_nn : 0 ≤ cR)
    (hr : |(r_hat : ℚ) / (2 : ℚ) ^ P - r_ex| ≤ cR * eps * d_ex)
    (hd : |(d_hat : ℚ) / (2 : ℚ) ^ P - d_ex| ≤ eps * d_ex)
    (hM : |r_ex / d_ex| ≤ M) :
    |(((r_hat * (2 : Int) ^ P) / d_hat : Int) : ℚ) / (2 : ℚ) ^ P - r_ex / d_ex| ≤
      ((cR + M) / (9999 / 10000)) * eps + 1 / (2 : ℚ) ^ P := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hP2_cast : (((2 : Int) ^ P : Int) : ℚ) = (2 : ℚ) ^ P := by rw [Int.cast_pow, Int.cast_ofNat]
  have hfl : |(((r_hat * (2 : Int) ^ P) / d_hat : Int) : ℚ) / (2 : ℚ) ^ P -
      ((r_hat : ℚ) / (2 : ℚ) ^ P) / ((d_hat : ℚ) / (2 : ℚ) ^ P)| ≤ 1 / (2 : ℚ) ^ P := by
    have h1 := t_int_div_err (r_hat * (2 : Int) ^ P) d_hat hdhat_pos
    have h2 : ((r_hat : ℚ) / (2 : ℚ) ^ P) / ((d_hat : ℚ) / (2 : ℚ) ^ P) =
        ((r_hat * (2 : Int) ^ P : Int) : ℚ) / (d_hat : ℚ) / (2 : ℚ) ^ P := by
      rw [Int.cast_mul, hP2_cast]; field_simp [hP_pos.ne']
    rw [h2, ← sub_div, abs_div, abs_of_pos hP_pos]
    exact div_le_div_of_nonneg_right h1 hP_pos.le
  set rh := (r_hat : ℚ) / (2 : ℚ) ^ P
  set dh := (d_hat : ℚ) / (2 : ℚ) ^ P
  have hdh_pos : 0 < dh := lt_of_lt_of_le (by positivity) hD_low
  have hrat : |rh / dh - r_ex / d_ex| ≤ ((cR + M) / (9999 / 10000)) * eps := by
    have hrew : rh / dh - r_ex / d_ex = ((rh - r_ex) - (r_ex / d_ex) * (dh - d_ex)) / dh := by
      field_simp [hd_pos.ne', hdh_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hdh_pos, div_le_iff₀ hdh_pos]
    have hnum : |(rh - r_ex) - (r_ex / d_ex) * (dh - d_ex)| ≤ (cR + M) * eps * d_ex := by
      calc _ ≤ |rh - r_ex| + |(r_ex / d_ex) * (dh - d_ex)| := abs_sub _ _
        _ = |rh - r_ex| + |r_ex / d_ex| * |dh - d_ex| := by rw [abs_mul]
        _ ≤ cR * eps * d_ex + M * (eps * d_ex) :=
            add_le_add hr (mul_le_mul hM hd (abs_nonneg _) (le_trans (abs_nonneg _) hM))
        _ = (cR + M) * eps * d_ex := by ring
    have hmul : ((cR + M) / (9999 / 10000)) * eps * ((9999 / 10000 : ℚ) * d_ex) =
        (cR + M) * eps * d_ex := by ring
    exact hnum.trans (hmul.symm.le.trans (mul_le_mul_of_nonneg_left hD_low (by
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM; positivity)))
  have htri : |(((r_hat * (2 : Int) ^ P) / d_hat : Int) : ℚ) / (2 : ℚ) ^ P - r_ex / d_ex| ≤
      |(((r_hat * (2 : Int) ^ P) / d_hat : Int) : ℚ) / (2 : ℚ) ^ P - rh / dh| + |rh / dh - r_ex / d_ex| := by
    have h := abs_add_le ((((r_hat * (2 : Int) ^ P) / d_hat : Int) : ℚ) / (2 : ℚ) ^ P - rh / dh) (rh / dh - r_ex / d_ex)
    rwa [sub_add_sub_cancel] at h
  linarith only [htri, hfl, hrat]

private theorem t_prod_term_err (a b : Int) (a_ex b_ex : ℚ) (P : Nat) :
    |(((a * b) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P - a_ex * b_ex| ≤
      |(a : ℚ) / (2 : ℚ) ^ P - a_ex| * |b_ex| +
      |(a : ℚ) / (2 : ℚ) ^ P| * |(b : ℚ) / (2 : ℚ) ^ P - b_ex| +
      1 / (2 : ℚ) ^ P := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ P := pow_pos (by decide) P
  have hP2_cast : (((2 : Int) ^ P : Int) : ℚ) = (2 : ℚ) ^ P := by rw [Int.cast_pow, Int.cast_ofNat]
  have hfl : |(((a * b) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P -
      ((a : ℚ) / (2 : ℚ) ^ P) * ((b : ℚ) / (2 : ℚ) ^ P)| ≤ 1 / (2 : ℚ) ^ P := by
    have h1 := t_int_div_err (a * b) ((2 : Int) ^ P) hP2_pos
    rw [hP2_cast] at h1
    have h2 : ((a : ℚ) / (2 : ℚ) ^ P) * ((b : ℚ) / (2 : ℚ) ^ P) =
        ((a * b : Int) : ℚ) / (2 : ℚ) ^ P / (2 : ℚ) ^ P := by rw [Int.cast_mul]; ring
    rw [h2, ← sub_div, abs_div, abs_of_pos hP_pos]
    exact div_le_div_of_nonneg_right h1 hP_pos.le
  set ah := (a : ℚ) / (2 : ℚ) ^ P; set bh := (b : ℚ) / (2 : ℚ) ^ P
  have hmul : |ah * bh - a_ex * b_ex| ≤ |ah - a_ex| * |b_ex| + |ah| * |bh - b_ex| := by
    have hrew : ah * bh - a_ex * b_ex = (ah - a_ex) * b_ex + ah * (bh - b_ex) := by ring
    rw [hrew]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have htri : |(((a * b) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P - a_ex * b_ex| ≤
      |(((a * b) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P - ah * bh| + |ah * bh - a_ex * b_ex| := by
    have h := abs_add_le ((((a * b) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P - ah * bh) (ah * bh - a_ex * b_ex)
    rwa [sub_add_sub_cancel] at h
  linarith only [htri, hfl, hmul]

/-- Tight reduced Cholesky row error (`B = 37/10`, `R = 73/100`, `M = 27/20`). -/
theorem fp_cholesky_reduced_err_tight {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G)
    (hi : i < k) (hsh2 : sh2 ≤ P)
    (hmu_i : ∀ j (hj : j < i), |gsMuQ B i j hi (by omega)| ≤ 501 / 1000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (P - sh2) -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (73 / 100 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        (27 / 20 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (0 < i → |(MU_row 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i 0 hi (by omega)| ≤ 1 / (2 : ℚ) ^ P) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
      (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hMU0_exact : ∀ (hi0 : 0 < i),
      |(MU_row 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i 0 hi (by omega)| ≤ 1 / (2 : ℚ) ^ P := fun hi0 => by
    have hR0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
      simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 (Nat.zero_le i)
    have hch := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
    have hR0Q : (R_row 0 : ℚ) / (2 : ℚ) ^ P = gsRS B i 0 hi (by omega) sh2 := by
      rw [hR0, hch, gram_shift_div_pow hsh2]
    have hD0_eq := inv.hD0_exact hi0
    have hD0_pos : 0 < D 0 := (t_gen_D_pos inv hi0).2
    have hmu0_eq : gsMuQ B i 0 hi (by omega) = (R_row 0 : ℚ) / (D 0 : ℚ) := by
      have hgs_p := gsSqS_pos B inv.hdet (by omega : 0 < k) sh2
      have h1 := gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hi0 sh2
      rw [← hR0Q, ← hD0_eq] at h1
      have hD0Q : (0 : ℚ) < (D 0 : ℚ) := by exact_mod_cast hD0_pos
      have : (R_row 0 : ℚ) / (D 0 : ℚ) = ((R_row 0 : ℚ) / (2 : ℚ) ^ P) / ((D 0 : ℚ) / (2 : ℚ) ^ P) := by
        field_simp [hP_pos.ne', hD0Q.ne']
      rw [this, h1, mul_div_cancel_right₀ _ (by rw [hD0_eq]; exact hgs_p.ne')]
    rw [hMU_def 0 hi0, hmu0_eq]
    have hP2_cast : (((2 : Int) ^ P : Int) : ℚ) = (2 : ℚ) ^ P := by rw [Int.cast_pow, Int.cast_ofNat]
    have h1 := t_int_div_err (R_row 0 * (2 : Int) ^ P) (D 0) hD0_pos
    have h2 : (R_row 0 : ℚ) / (D 0 : ℚ) = ((R_row 0 * (2 : Int) ^ P : Int) : ℚ) / (D 0 : ℚ) / (2 : ℚ) ^ P := by
      rw [Int.cast_mul, hP2_cast]; field_simp [hP_pos.ne']
    rw [h2, ← sub_div, abs_div, abs_of_pos hP_pos]
    exact div_le_div_of_nonneg_right h1 hP_pos.le
  have hM_abs_of : ∀ a b (ha : a < i) (hb : b < a), |(MU a b : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := fun a b ha hb => by
    have hmu_ab := inv.hmu a b ha hb
    have hGl : G b ≤ G k := inv.hG_le b (by omega)
    have hpow : (37 / 10 : ℚ) ^ b ≤ (37 / 10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : G b * (37 / 10 : ℚ) ^ b ≤ G k * (37 / 10 : ℚ) ^ k :=
      mul_le_mul hGl hpow (by positivity) (by linarith only [inv.hG_ge1 k])
    have hsm : (27 / 20 : ℚ) * (G b * (37 / 10 : ℚ) ^ b / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [inv.hG_ge1 k]) (by positivity)
      calc (27 / 20 : ℚ) * (G b * (37 / 10 : ℚ) ^ b)
          ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
        _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ P := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
    have htri := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)) (gsMuQ B a b (by omega) (by omega))
    rw [sub_add_cancel] at htri
    linarith only [htri, inv.hMU_err a b ha hb, hsm, hmu_ab]
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (73 / 100 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        (27 / 20 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j := gsSqS_pos B inv.hdet (by omega : j < k) sh2
      have hGj_pos : 0 < G j := by linarith only [inv.hG_ge1 j]
      by_cases hj0 : j = 0
      · subst hj0
        have hR0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
          simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 (Nat.zero_le i)
        have hch := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        refine ⟨by rw [hR0, hch, gram_shift_div_pow hsh2, sub_self, abs_zero]; positivity, ?_⟩
        refine (hMU0_exact hj).trans ?_
        rw [pow_zero, mul_one, mul_div_assoc']
        exact div_le_div_of_nonneg_right (show (1 : ℚ) ≤ (27 / 20 : ℚ) * G 0 by linarith only [inv.hG_ge1 0]) hP_pos.le
      · have hj1 : 1 ≤ j := by omega
        have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
            (73 / 100 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
          have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) / (2 : ℚ) ^ sh2 -
              ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_def j (by omega), Int.cast_sub, sub_div, gram_shift_div_pow hsh2, Int.cast_sum, Finset.sum_div,
                Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
            congr 1; exact Finset.sum_congr rfl fun l _ => by simp only [hj, ↓reduceIte]
          have hch := gsRS_eq_cholesky B hi (by omega : j < k) sh2
          have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2 =
              ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          rw [hsub]
          have hterm_bd : ∀ l : Fin j,
              |(((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
                gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2| ≤
              ((if l.val = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l.val) * alpha ^ (j - l.val) + alpha ^ j) *
                (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := fun l => by
            have hlj : l.val < j := l.isLt
            have hpt := t_prod_term_err (MU j l.val) (R_row l.val) (gsMuQ B j l.val (by omega) (by omega)) (gsRS B i l.val hi (by omega) sh2) P
            have hM_abs := hM_abs_of j l.val hj hlj
            have hr_abs : |gsRS B i l.val hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2 := by
              rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) (by omega) sh2, abs_mul, abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
              exact mul_le_mul_of_nonneg_right (hmu_i l.val (by omega)) (gsSqS_pos B inv.hdet (by omega) sh2).le
            have hR_l := (ih l.val hlj (by omega)).1
            have hrat := t_gen_ratio inv hlj.le hj
            have hlow := t_gen_lower inv hj
            have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha ^ j * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
              calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * (gsSqS B j (by omega) sh2 * G j)) := mul_le_mul_of_nonneg_left hlow (by positivity)
                _ = _ := by ring
            by_cases hl0 : l.val = 0
            · have hl0' : l.val = 0 := hl0
              have hR0_z : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
                simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 (Nat.zero_le i)
              have hR0_err : (R_row 0 : ℚ) / (2 : ℚ) ^ P - gsRS B i 0 hi (by omega) sh2 = 0 := by
                have hch0 := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
                simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch0
                rw [hR0_z, hch0, gram_shift_div_pow hsh2, sub_self]
              have hM0 := inv.hMU0_err j hj (by omega)
              have h0_le : |(MU j 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B j 0 (by omega) (by omega)| *
                  |gsRS B i 0 hi (by omega) sh2| ≤
                  (501 / 1000 : ℚ) * alpha ^ j * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                have hr0 : |gsRS B i 0 hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B 0 (by omega) sh2 := by
                  rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) (by omega) sh2, abs_mul, abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
                  exact mul_le_mul_of_nonneg_right (hmu_i 0 (by omega)) (gsSqS_pos B inv.hdet (by omega) sh2).le
                have hrat0 := t_gen_ratio inv (Nat.zero_le j) hj; rw [Nat.sub_zero] at hrat0
                calc _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * gsSqS B 0 (by omega) sh2) :=
                      mul_le_mul hM0 hr0 (abs_nonneg _) (by positivity)
                  _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * (gsSqS B 0 (by omega) sh2 * G 0)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (gsSqS_pos B inv.hdet (by omega) sh2).le (inv.hG_ge1 0)) (by norm_num)) (by positivity)
                  _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * (alpha ^ j * (gsSqS B j (by omega) sh2 * G j))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat0 (by norm_num)) (by positivity)
                  _ = _ := by ring
              have hpt0 : |(((MU j 0 * R_row 0) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
                    gsMuQ B j 0 (by omega) (by omega) * gsRS B i 0 hi (by omega) sh2| ≤
                  |(MU j 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B j 0 (by omega) (by omega)| * |gsRS B i 0 hi (by omega) sh2| +
                  1 / (2 : ℚ) ^ P := by
                have hp := t_prod_term_err (MU j 0) (R_row 0) (gsMuQ B j 0 (by omega) (by omega)) (gsRS B i 0 hi (by omega) sh2) P
                rw [hR0_err, abs_zero, mul_zero, add_zero] at hp; exact hp
              have hrew_l : l = ⟨0, hj1⟩ := Fin.ext hl0'
              rw [hrew_l]; dsimp only; rw [ite_eq_left rfl, Nat.sub_zero]
              linarith only [hpt0, h0_le, ht3]
            · rw [ite_eq_right hl0]
              have hM_err := inv.hMU_err j l.val hj hlj
              have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                  |gsRS B i l.val hi (by omega) sh2| ≤
                  ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                calc _ ≤ ((27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2) :=
                      mul_le_mul hM_err hr_abs (abs_nonneg _) (by have := inv.hG_ge1 l.val; positivity)
                  _ = ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                  _ ≤ ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by ring
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsRS B i l.val hi (by omega) sh2| ≤
                  ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                calc _ ≤ (502 / 1000 : ℚ) * ((73 / 100 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqS B l.val (by omega) sh2) :=
                      mul_le_mul hM_abs hR_l (abs_nonneg _) (by norm_num)
                  _ = ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                  _ ≤ ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by ring
              have hcoeff : (27 / 20 : ℚ) * (501 / 1000 : ℚ) + (502 / 1000 : ℚ) * (73 / 100 : ℚ) = 104281 / 100000 := by norm_num
              have hsum12 : ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 +
                  ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 =
                  (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l.val * alpha ^ (j - l.val) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                rw [← hcoeff]; ring
              linarith only [hpt, ht1, ht2, ht3, hsum12]
          have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
              ((∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * alpha ^ (j - l)) +
                ((501 / 1000 : ℚ) + (j : ℚ)) * alpha ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
            calc _ ≤ ∑ l : Fin j, |(((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
                  gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ => abs_sub_comm _ _)
              _ ≤ ∑ l : Fin j, ((if l.val = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l.val) * alpha ^ (j - l.val) + alpha ^ j) *
                  (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := Finset.sum_le_sum fun l _ => hterm_bd l
              _ = _ := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    Fin.sum_univ_eq_sum_range (fun l => (if l = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l) * alpha ^ (j - l)) j,
                    show Finset.range j = insert 0 (Finset.Ico 1 j) by ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
                    Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
                simp only [↓reduceIte, Nat.sub_zero]
                have hico : ∑ l ∈ Finset.Ico 1 j, (if l = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l) * alpha ^ (j - l) =
                    ∑ l ∈ Finset.Ico 1 j, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * alpha ^ (j - l) :=
                  Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (by have := (Finset.mem_Ico.mp hl).1; omega)]
                rw [hico]; ring
          have hgeom := t_red_geom_sum_le (by linarith only [inv.halpha_ge]) inv.halpha_le hj1
          calc _ ≤ ((73 / 100 : ℚ) * (37 / 10 : ℚ) ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 :=
                hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom (by positivity)) hgs_j.le)
            _ = (73 / 100 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by ring
        have hD := t_gen_D_pos inv hj
        have hquot := t_quot_err_tight (P := P) hgs_j hD.2 hD.1 (by positivity : 0 ≤ G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P)
          (by norm_num : (0 : ℚ) ≤ 73 / 100) hR_err (inv.hD_err j hj)
          (M := 501 / 1000) (by rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne']; exact hmu_i j hj)
        rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne', ← hMU_def j hj] at hquot
        have h1P : 1 / (2 : ℚ) ^ P ≤ (10 / 37 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) := by
          have hp : (37 / 10 : ℚ) ≤ G j * (37 / 10 : ℚ) ^ j := by
            have h1 : (37 / 10 : ℚ) ≤ (37 / 10 : ℚ) ^ j := by
              simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) hj1
            exact h1.trans (le_mul_of_one_le_left (by positivity) (inv.hG_ge1 j))
          have h2 : (1 : ℚ) ≤ (10 / 37 : ℚ) * (G j * (37 / 10 : ℚ) ^ j) := by linarith only [hp]
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h2 hP_pos.le
        have hMU_err : |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
            (27 / 20 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) := by
          by_cases hj2 : 2 ≤ j
          · have h1P2 : 1 / (2 : ℚ) ^ P ≤ (100 / 1369 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) := by
              have hp : (1369 / 100 : ℚ) ≤ G j * (37 / 10 : ℚ) ^ j := by
                have h1 : (37 / 10 : ℚ) ^ 2 ≤ (37 / 10 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hj2
                have h2 : (37 / 10 : ℚ) ^ 2 = 1369 / 100 := by norm_num
                exact (h2 ▸ h1).trans (le_mul_of_one_le_left (by positivity) (inv.hG_ge1 j))
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith only [hp]) hP_pos.le
            have hc2 : (73 / 100 + 501 / 1000) / (9999 / 10000) + (100 / 1369 : ℚ) ≤ 27 / 20 := by norm_num
            have hnn : 0 ≤ G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
            linarith only [hquot, h1P2, mul_le_mul_of_nonneg_right hc2 hnn]
          · have hj_eq : j = 1 := by omega
            subst hj_eq
            have hR0_z : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
              simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 (Nat.zero_le i)
            have hR0_err : (R_row 0 : ℚ) / (2 : ℚ) ^ P - gsRS B i 0 hi (by omega) sh2 = 0 := by
              have hch0 := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
              simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch0
              rw [hR0_z, hch0, gram_shift_div_pow hsh2, sub_self]
            have hR1_j : (R_row 1 : ℚ) / (2 : ℚ) ^ P - gsRS B i 1 hi (by omega) sh2 =
                gsMuQ B 1 0 (by omega) (by omega) * gsRS B i 0 hi (by omega) sh2 -
                (((MU 1 0 * R_row 0) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P := by
              have h1 := hR_def 1 (by omega)
              rw [Finset.sum_range_one] at h1; simp only [hj, ↓reduceIte] at h1
              have hch := gsRS_eq_cholesky B hi (by omega : 1 < k) sh2
              have hf : ∑ l : Fin 1, gsMuQ B 1 l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 =
                  gsMuQ B 1 0 (by omega) (by omega) * gsRS B i 0 hi (by omega) sh2 := by
                rw [Fin.sum_univ_one]; rfl
              rw [h1, Int.cast_sub, sub_div, gram_shift_div_pow hsh2, hch, hf]; ring
            have hR1_tight : |(R_row 1 : ℚ) / (2 : ℚ) ^ P - gsRS B i 1 hi (by omega) sh2| ≤
                (56 / 100 : ℚ) * (G 1 * (37 / 10 : ℚ) ^ 1 / (2 : ℚ) ^ P) * gsSqS B 1 (by omega) sh2 := by
              have hpt := t_prod_term_err (MU 1 0) (R_row 0) (gsMuQ B 1 0 (by omega) (by omega)) (gsRS B i 0 hi (by omega) sh2) P
              rw [hR0_err, abs_zero, mul_zero, add_zero] at hpt
              have hM0 := inv.hMU0_err 1 hj (by decide)
              have hr0 : |gsRS B i 0 hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B 0 (by omega) sh2 := by
                rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) (by omega) sh2, abs_mul, abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
                exact mul_le_mul_of_nonneg_right (hmu_i 0 (by omega)) (gsSqS_pos B inv.hdet (by omega) sh2).le
              have hrat0 := t_gen_ratio inv (by decide : 0 ≤ 1) hj; simp only [Nat.sub_zero, pow_one] at hrat0
              have hlow1 := t_gen_lower inv hj; rw [pow_one] at hlow1
              have h0_le : |(MU 1 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B 1 0 (by omega) (by omega)| * |gsRS B i 0 hi (by omega) sh2| ≤
                  (501 / 1000 : ℚ) * alpha * (G 1 / (2 : ℚ) ^ P) * gsSqS B 1 (by omega) sh2 := by
                calc _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * gsSqS B 0 (by omega) sh2) := mul_le_mul hM0 hr0 (abs_nonneg _) (by positivity)
                  _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * (gsSqS B 0 (by omega) sh2 * G 0)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (gsSqS_pos B inv.hdet (by omega) sh2).le (inv.hG_ge1 0)) (by norm_num)) (by positivity)
                  _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * (alpha * (gsSqS B 1 (by omega) sh2 * G 1))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat0 (by norm_num)) (by positivity)
                  _ = _ := by ring
              have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha * (G 1 / (2 : ℚ) ^ P) * gsSqS B 1 (by omega) sh2 := by
                calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                  _ ≤ (1 / (2 : ℚ) ^ P) * (alpha * (gsSqS B 1 (by omega) sh2 * G 1)) := mul_le_mul_of_nonneg_left hlow1 (by positivity)
                  _ = _ := by ring
              rw [hR1_j, abs_sub_comm]
              have hnum : (1501 / 1000 : ℚ) * alpha ≤ (56 / 100 : ℚ) * (37 / 10 : ℚ) := by linarith only [inv.halpha_le]
              calc _ ≤ (1501 / 1000 : ℚ) * alpha * (G 1 / (2 : ℚ) ^ P) * gsSqS B 1 (by omega) sh2 := by linarith only [hpt, h0_le, ht3]
                _ ≤ (56 / 100 : ℚ) * (37 / 10 : ℚ) * (G 1 / (2 : ℚ) ^ P) * gsSqS B 1 (by omega) sh2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) hgs_j.le
                _ = (56 / 100 : ℚ) * (G 1 * (37 / 10 : ℚ) ^ 1 / (2 : ℚ) ^ P) * gsSqS B 1 (by omega) sh2 := by rw [pow_one]; ring
            have hq1 := t_quot_err_tight (P := P) hgs_j hD.2 hD.1 (by positivity : 0 ≤ G 1 * (37 / 10 : ℚ) ^ 1 / (2 : ℚ) ^ P)
              (by norm_num : (0 : ℚ) ≤ 56 / 100) hR1_tight (inv.hD_err 1 hj)
              (M := 501 / 1000) (by rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne']; exact hmu_i 1 hj)
            rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne', ← hMU_def 1 hj] at hq1
            have hc1 : (56 / 100 + 501 / 1000) / (9999 / 10000) + (10 / 37 : ℚ) ≤ 27 / 20 := by norm_num
            have h1P1 : 1 / (2 : ℚ) ^ P ≤ (10 / 37 : ℚ) * (G 1 * (37 / 10 : ℚ) ^ 1 / (2 : ℚ) ^ P) := by
              rw [pow_one, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith only [inv.hG_ge1 1]) hP_pos.le
            have hnn1 : 0 ≤ G 1 * (37 / 10 : ℚ) ^ 1 / (2 : ℚ) ^ P := by have := inv.hG_ge1 1; positivity
            linarith only [hq1, h1P1, mul_le_mul_of_nonneg_right hc1 hnn1]
        exact ⟨hR_err, hMU_err⟩
  refine ⟨hpref, hMU0_exact, fun hi1 => ?_⟩
  have hgs_im1 := gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2
  have hR_i : (R_row i : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) / (2 : ℚ) ^ sh2 -
      ∑ l : Fin i, ((((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_def i le_rfl, Int.cast_sub, sub_div, gram_shift_div_pow hsh2, Int.cast_sum, Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun l => (((MU_row l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) i]
    congr 1; exact Finset.sum_congr rfl fun l _ => by simp only [lt_irrefl i, ↓reduceIte]
  have hch := gsRS_eq_cholesky B hi hi sh2; rw [gsRS_self B inv.hdet hi sh2] at hch
  have hsub : (R_row i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2 =
      ∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2 -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_i, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [hsub]
  have hsum_le : |∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2 -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
      ((∑ l ∈ Finset.Ico 1 i, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * alpha ^ (i - l)) +
        ((501 / 1000 : ℚ) + (i : ℚ)) * alpha ^ i) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
    calc _ ≤ ∑ l : Fin i, |(((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
          gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ => abs_sub_comm _ _)
      _ ≤ ∑ l : Fin i, ((if l.val = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l.val) * alpha ^ (i - l.val) + alpha ^ i) *
          (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := Finset.sum_le_sum fun l _ => by
        have hli : l.val < i := l.isLt
        have hpt := t_prod_term_err (MU_row l.val) (R_row l.val) (gsMuQ B i l.val hi (by omega)) (gsRS B i l.val hi (by omega) sh2) P
        have hM_l := (hpref l.val hli).2
        have hR_l := (hpref l.val hli).1
        have hM_abs : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
          have hGl : G l.val ≤ G k := inv.hG_le l.val (by omega)
          have hpow : (37 / 10 : ℚ) ^ l.val ≤ (37 / 10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hmul : G l.val * (37 / 10 : ℚ) ^ l.val ≤ G k * (37 / 10 : ℚ) ^ k :=
            mul_le_mul hGl hpow (by positivity) (by linarith only [inv.hG_ge1 k])
          have hsm : (27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]
            have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [inv.hG_ge1 k]) (by positivity)
            calc (27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val)
                ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
              _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
              _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ P := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
          have htri := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)) (gsMuQ B i l.val hi (by omega))
          rw [sub_add_cancel] at htri; linarith only [htri, hM_l, hsm, hmu_i l.val hli]
        have hr_abs : |gsRS B i l.val hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2 := by
          rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hli sh2, abs_mul, abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
          exact mul_le_mul_of_nonneg_right (hmu_i l.val hli) (gsSqS_pos B inv.hdet (by omega) sh2).le
        have hrat : gsSqS B l.val (by omega) sh2 * G l.val ≤ alpha ^ (i - l.val) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)) :=
          (t_gen_ratio inv (by omega : l.val ≤ i - 1) (by omega : i - 1 < i)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ inv.halpha_ge (by omega))
              (mul_nonneg (gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2).le (by linarith only [inv.hG_ge1 (i - 1)])))
        have hlow0 := t_gen_lower inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ alpha ^ i * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)) :=
          hlow0.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ inv.halpha_ge (by omega))
            (mul_nonneg (gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2).le (by linarith only [inv.hG_ge1 (i - 1)])))
        have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha ^ i * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ i * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) := mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        by_cases hl0 : l.val = 0
        · have hl0' : l.val = 0 := hl0
          have hR0_z : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
            simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 (Nat.zero_le i)
          have hR0_err : (R_row 0 : ℚ) / (2 : ℚ) ^ P - gsRS B i 0 hi (by omega) sh2 = 0 := by
            have hch0 := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch0
            rw [hR0_z, hch0, gram_shift_div_pow hsh2, sub_self]
          have hM0 := hMU0_exact hi1
          have hr0 : |gsRS B i 0 hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B 0 (by omega) sh2 := by
            rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) (by omega) sh2, abs_mul, abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
            exact mul_le_mul_of_nonneg_right (hmu_i 0 (by omega)) (gsSqS_pos B inv.hdet (by omega) sh2).le
          have hrat0 := t_gen_ratio inv (Nat.zero_le (i - 1)) (by omega : i - 1 < i)
          have hrat0' : gsSqS B 0 (by omega) sh2 * G 0 ≤ alpha ^ i * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)) := by
            rw [Nat.sub_zero] at hrat0
            exact hrat0.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ inv.halpha_ge (by omega))
              (mul_nonneg (gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2).le (by linarith only [inv.hG_ge1 (i - 1)])))
          have h0_le : |(MU_row 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i 0 hi (by omega)| * |gsRS B i 0 hi (by omega) sh2| ≤
              (501 / 1000 : ℚ) * alpha ^ i * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
            calc _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * gsSqS B 0 (by omega) sh2) := mul_le_mul hM0 hr0 (abs_nonneg _) (by positivity)
              _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * (gsSqS B 0 (by omega) sh2 * G 0)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (gsSqS_pos B inv.hdet (by omega) sh2).le (inv.hG_ge1 0)) (by norm_num)) (by positivity)
              _ ≤ (1 / (2 : ℚ) ^ P) * ((501 / 1000 : ℚ) * (alpha ^ i * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat0' (by norm_num)) (by positivity)
              _ = _ := by ring
          have hpt0 : |(((MU_row 0 * R_row 0) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
                gsMuQ B i 0 hi (by omega) * gsRS B i 0 hi (by omega) sh2| ≤
              |(MU_row 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i 0 hi (by omega)| * |gsRS B i 0 hi (by omega) sh2| +
              1 / (2 : ℚ) ^ P := by
            have hp := t_prod_term_err (MU_row 0) (R_row 0) (gsMuQ B i 0 hi (by omega)) (gsRS B i 0 hi (by omega) sh2) P
            rw [hR0_err, abs_zero, mul_zero, add_zero] at hp; exact hp
          have hrew_l : l = ⟨0, hi1⟩ := Fin.ext hl0'
          rw [hrew_l]; dsimp only; rw [ite_eq_left rfl, Nat.sub_zero]
          linarith only [hpt0, h0_le, ht3]
        · rw [ite_eq_right hl0]
          have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| * |gsRS B i l.val hi (by omega) sh2| ≤
              ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (i - l.val)) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
            calc _ ≤ ((27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2) :=
                  mul_le_mul hM_l hr_abs (abs_nonneg _) (by have := inv.hG_ge1 l.val; positivity)
              _ = ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
              _ ≤ ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (i - l.val) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) :=
                  mul_le_mul_of_nonneg_left hrat (by positivity)
              _ = _ := by ring
          have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsRS B i l.val hi (by omega) sh2| ≤
              ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (i - l.val)) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
            calc _ ≤ (502 / 1000 : ℚ) * ((73 / 100 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqS B l.val (by omega) sh2) :=
                  mul_le_mul hM_abs hR_l (abs_nonneg _) (by norm_num)
              _ = ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
              _ ≤ ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (i - l.val) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) :=
                  mul_le_mul_of_nonneg_left hrat (by positivity)
              _ = _ := by ring
          have hcoeff : (27 / 20 : ℚ) * (501 / 1000 : ℚ) + (502 / 1000 : ℚ) * (73 / 100 : ℚ) = 104281 / 100000 := by norm_num
          have hsum12 : ((27 / 20 : ℚ) * (501 / 1000 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (i - l.val)) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 +
              ((502 / 1000 : ℚ) * (73 / 100 : ℚ)) * ((37 / 10 : ℚ) ^ l.val * alpha ^ (i - l.val)) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 =
              (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l.val * alpha ^ (i - l.val) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
            rw [← hcoeff]; ring
          linarith only [hpt, ht1, ht2, ht3, hsum12]
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Fin.sum_univ_eq_sum_range (fun l => (if l = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l) * alpha ^ (i - l)) i,
            show Finset.range i = insert 0 (Finset.Ico 1 i) by ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
        simp only [↓reduceIte, Nat.sub_zero]
        have hico : ∑ l ∈ Finset.Ico 1 i, (if l = 0 then (501 / 1000 : ℚ) else (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l) * alpha ^ (i - l) =
            ∑ l ∈ Finset.Ico 1 i, (104281 / 100000 : ℚ) * (37 / 10 : ℚ) ^ l * alpha ^ (i - l) :=
          Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (by have := (Finset.mem_Ico.mp hl).1; omega)]
        rw [hico]; ring
  have hgeom := t_red_geom_sum_le (by linarith only [inv.halpha_ge]) inv.halpha_le hi1
  calc _ ≤ ((73 / 100 : ℚ) * (37 / 10 : ℚ) ^ i) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 :=
        hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom (div_nonneg (by linarith only [inv.hG_ge1 (i - 1)]) hP_pos.le)) hgs_im1.le)
    _ = (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by ring

-- =====================================================================
-- Section 4: Tight Unreduced Cholesky, Size-Reduction, Lovász & Fit
-- =====================================================================

/-- Tight unreduced Cholesky row error (`B_ur = 9/2`, saving `76` bits vs `10^k`). -/
theorem fp_cholesky_unreduced_err_tight {k i P sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G)
    (hi : i < k) (hsh2 : sh2 ≤ P) (hS1 : 1 ≤ S1)
    (hGsq_ge1 : 1 ≤ G_sqrt) (hGsq : G k ≤ G_sqrt ^ 2)
    (hrow : rowSqS B i hi sh2 ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (P - sh2) -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        3 * (G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith only [hS1]
  have hGsq_pos : (0 : ℚ) < G_sqrt := by linarith only [hGsq_ge1]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j := gsSqS_pos B inv.hdet (by omega : j < k) sh2
    have hGj_pos : 0 < G j := by linarith only [inv.hG_ge1 j]
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
          simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 hj
        have hch := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        rw [h0, hch, gram_shift_div_pow hsh2, sub_self, abs_zero]; positivity
      · have hj1 : 1 ≤ j := by omega
        have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) / (2 : ℚ) ^ sh2 -
            ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_def j hj, Int.cast_sub, sub_div, gram_shift_div_pow hsh2, Int.cast_sum, Finset.sum_div,
              Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
        have hch := gsRS_eq_cholesky B hi (by omega : j < k) sh2
        have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2 =
            ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        rw [hsub]
        have hterm_bd : ∀ l : Fin j,
            |(((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
              gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2| ≤
            ((if l.val = 0 then (1 : ℚ) else (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val) * alpha ^ (j - l.val) + alpha ^ j) *
              (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := fun l => by
          have hlj : l.val < j := l.isLt
          have hpt := t_prod_term_err (MU j l.val) (R_row l.val) (gsMuQ B j l.val (by omega) (by omega)) (gsRS B i l.val hi (by omega) sh2) P
          have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
            have hmu_jl := inv.hmu j l.val hj hlj
            have hGl : G l.val ≤ G k := inv.hG_le l.val (by omega)
            have hpow : (37 / 10 : ℚ) ^ l.val ≤ (37 / 10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmul : G l.val * (37 / 10 : ℚ) ^ l.val ≤ G k * (37 / 10 : ℚ) ^ k :=
              mul_le_mul hGl hpow (by positivity) (by linarith only [inv.hG_ge1 k])
            have hsm : (27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
              rw [mul_div_assoc', div_le_iff₀ hP_pos]
              have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [inv.hG_ge1 k]) (by positivity)
              calc (27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val)
                  ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
                _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
                _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ P := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
            have htri := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)) (gsMuQ B j l.val (by omega) (by omega))
            rw [sub_add_cancel] at htri; linarith only [htri, inv.hMU_err j l.val hj hlj, hsm, hmu_jl]
          have hr_abs := t_gen_gsRS_abs_le inv hi (by omega : l.val < i) hS1_pos.le hGsq_pos.le
            ((inv.hG_le l.val (by omega)).trans hGsq) hrow
          have hR_l := (ih l.val hlj (by omega)).1
          have hrat := t_gen_ratio inv hlj.le hj
          have hlow := t_gen_lower inv hj
          have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha ^ j * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
            have hSG : (1 : ℚ) ≤ G_sqrt * S1 := by
              calc (1 : ℚ) = 1 * 1 := by ring
                _ ≤ G_sqrt * S1 := mul_le_mul hGsq_ge1 hS1 (by norm_num) hGsq_pos.le
            calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 * 1 := by ring
              _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * (gsSqS B j (by omega) sh2 * G j)) * (G_sqrt * S1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hlow (by positivity)) hSG (by norm_num) (by positivity)
              _ = _ := by ring
          by_cases hl0 : l.val = 0
          · have hl0' : l.val = 0 := hl0
            have hR0_z : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
              simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 (by omega)
            have hR0_err : (R_row 0 : ℚ) / (2 : ℚ) ^ P - gsRS B i 0 hi (by omega) sh2 = 0 := by
              have hch0 := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
              simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch0
              rw [hR0_z, hch0, gram_shift_div_pow hsh2, sub_self]
            have hM0 := inv.hMU0_err j hj (by omega)
            have hr0 : |gsRS B i 0 hi (by omega) sh2| ≤ S1 * G_sqrt * gsSqS B 0 (by omega) sh2 := by
              have h := t_gen_gsRS_abs_le inv hi (by omega : 0 < i) hS1_pos.le hGsq_pos.le ((inv.hG_le 0 (by omega)).trans hGsq) hrow
              rwa [pow_zero, mul_one] at h
            have hrat0 := t_gen_ratio inv (Nat.zero_le j) hj; rw [Nat.sub_zero] at hrat0
            have h0_le : |(MU j 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B j 0 (by omega) (by omega)| *
                |gsRS B i 0 hi (by omega) sh2| ≤
                (1 : ℚ) * alpha ^ j * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
              calc _ ≤ (1 / (2 : ℚ) ^ P) * (S1 * G_sqrt * gsSqS B 0 (by omega) sh2) := mul_le_mul hM0 hr0 (abs_nonneg _) (by positivity)
                _ ≤ (1 / (2 : ℚ) ^ P) * (S1 * G_sqrt * (gsSqS B 0 (by omega) sh2 * G 0)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (gsSqS_pos B inv.hdet (by omega) sh2).le (inv.hG_ge1 0)) (by positivity)) (by positivity)
                _ ≤ (1 / (2 : ℚ) ^ P) * (S1 * G_sqrt * (alpha ^ j * (gsSqS B j (by omega) sh2 * G j))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat0 (by positivity)) (by positivity)
                _ = _ := by ring
            have hpt0 : |(((MU j 0 * R_row 0) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
                  gsMuQ B j 0 (by omega) (by omega) * gsRS B i 0 hi (by omega) sh2| ≤
                |(MU j 0 : ℚ) / (2 : ℚ) ^ P - gsMuQ B j 0 (by omega) (by omega)| * |gsRS B i 0 hi (by omega) sh2| +
                1 / (2 : ℚ) ^ P := by
              have hp := t_prod_term_err (MU j 0) (R_row 0) (gsMuQ B j 0 (by omega) (by omega)) (gsRS B i 0 hi (by omega) sh2) P
              rw [hR0_err, abs_zero, mul_zero, add_zero] at hp; exact hp
            have hrew_l : l = ⟨0, hj1⟩ := Fin.ext hl0'
            rw [hrew_l]; dsimp only; rw [ite_eq_left rfl, Nat.sub_zero]
            linarith only [hpt0, h0_le, ht3]
          · rw [ite_eq_right hl0]
            have hM_err := inv.hMU_err j l.val hj hlj
            have hpow_le : (37 / 10 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val ≤ (9 / 2 : ℚ) ^ l.val := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) l.val
            have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                |gsRS B i l.val hi (by omega) sh2| ≤
                ((27 / 20 : ℚ) * (9 / 2 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
              calc _ ≤ ((27 / 20 : ℚ) * (G l.val * (37 / 10 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * G_sqrt * (6 / 5 : ℚ) ^ l.val * gsSqS B l.val (by omega) sh2) :=
                    mul_le_mul hM_err hr_abs (abs_nonneg _) (by have := inv.hG_ge1 l.val; positivity)
                _ = (27 / 20 : ℚ) * ((37 / 10 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val) * (G_sqrt * S1 / (2 : ℚ) ^ P) * (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                _ ≤ (27 / 20 : ℚ) * (9 / 2 : ℚ) ^ l.val * (G_sqrt * S1 / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)) hrat (mul_nonneg (gsSqS_pos B inv.hdet (by omega) sh2).le (by linarith only [inv.hG_ge1 l.val])) (by positivity)
                _ = _ := by ring
            have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsRS B i l.val hi (by omega) sh2| ≤
                ((502 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
              calc _ ≤ (502 / 1000 : ℚ) * ((G l.val * G_sqrt * (9 / 2 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqS B l.val (by omega) sh2) :=
                    mul_le_mul hM_abs hR_l (abs_nonneg _) (by norm_num)
                _ = (502 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val * (G_sqrt * S1 / (2 : ℚ) ^ P) * (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                _ ≤ (502 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val * (G_sqrt * S1 / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                    mul_le_mul_of_nonneg_left hrat (by positivity)
                _ = _ := by ring
            have hc1852 : (27 / 20 : ℚ) + (502 / 1000 : ℚ) = 1852 / 1000 := by norm_num
            have hsum12 : ((27 / 20 : ℚ) * (9 / 2 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 +
                ((502 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 =
                ((1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
              rw [← hc1852]; ring
            linarith only [hpt, ht1, ht2, ht3, hsum12]
        have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
            ((∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * alpha ^ (j - l)) +
              (1 + (j : ℚ)) * alpha ^ j) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
          calc _ ≤ ∑ l : Fin j, |(((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P -
                gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ => abs_sub_comm _ _)
            _ ≤ ∑ l : Fin j, ((if l.val = 0 then (1 : ℚ) else (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l.val) * alpha ^ (j - l.val) + alpha ^ j) *
                (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := Finset.sum_le_sum fun l _ => hterm_bd l
            _ = _ := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Fin.sum_univ_eq_sum_range (fun l => (if l = 0 then (1 : ℚ) else (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l) * alpha ^ (j - l)) j,
                  show Finset.range j = insert 0 (Finset.Ico 1 j) by ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
                  Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
              simp only [↓reduceIte, Nat.sub_zero]
              have hico : ∑ l ∈ Finset.Ico 1 j, (if l = 0 then (1 : ℚ) else (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l) * alpha ^ (j - l) =
                  ∑ l ∈ Finset.Ico 1 j, (1852 / 1000 : ℚ) * (9 / 2 : ℚ) ^ l * alpha ^ (j - l) :=
                Finset.sum_congr rfl fun l hl => by rw [ite_eq_right (by have := (Finset.mem_Ico.mp hl).1; omega)]
              rw [hico]; ring
        have hgeom := t_unred_geom_sum_le (by linarith only [inv.halpha_ge]) inv.halpha_le hj1
        calc _ ≤ (9 / 2 : ℚ) ^ j * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 :=
              hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom (by positivity)) hgs_j.le)
          _ = (G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by ring
    have hD := t_gen_D_pos inv hj
    set eps : ℚ := G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ P
    have heps_nn : 0 ≤ eps := by positivity
    have hR_e : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤ 1 * eps * gsSqS B j (by omega) sh2 := by
      rwa [one_mul]
    have hD_e : |(D j : ℚ) / (2 : ℚ) ^ P - gsSqS B j (by omega) sh2| ≤ (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 :=
      inv.hD_err j hj
    have hM_bd : |gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ j := by
      rw [abs_div, abs_of_pos hgs_j, div_le_iff₀ hgs_j]
      exact t_gen_gsRS_abs_le inv hi hj hS1_pos.le hGsq_pos.le ((inv.hG_le j (by omega)).trans hGsq) hrow
    have hdh_pos : 0 < (D j : ℚ) / (2 : ℚ) ^ P := lt_of_lt_of_le (by positivity) hD.1
    have hfl : |(((R_row j * (2 : Int) ^ P) / D j : Int) : ℚ) / (2 : ℚ) ^ P -
        ((R_row j : ℚ) / (2 : ℚ) ^ P) / ((D j : ℚ) / (2 : ℚ) ^ P)| ≤ 1 / (2 : ℚ) ^ P := by
      have hP2_cast : (((2 : Int) ^ P : Int) : ℚ) = (2 : ℚ) ^ P := by rw [Int.cast_pow, Int.cast_ofNat]
      have h1 := t_int_div_err (R_row j * (2 : Int) ^ P) (D j) hD.2
      have h2 : ((R_row j : ℚ) / (2 : ℚ) ^ P) / ((D j : ℚ) / (2 : ℚ) ^ P) =
          ((R_row j * (2 : Int) ^ P : Int) : ℚ) / (D j : ℚ) / (2 : ℚ) ^ P := by
        rw [Int.cast_mul, hP2_cast]; field_simp [hP_pos.ne']
      rw [h2, ← sub_div, abs_div, abs_of_pos hP_pos]; exact div_le_div_of_nonneg_right h1 hP_pos.le
    have hpow_le : (37 / 10 : ℚ) ^ j * (6 / 5 : ℚ) ^ j ≤ (9 / 2 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hnum_bd : |((R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2) -
        (gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2) * ((D j : ℚ) / (2 : ℚ) ^ P - gsSqS B j (by omega) sh2)| ≤
        2 * eps * gsSqS B j (by omega) sh2 := by
      have ht2 : |gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2| * |(D j : ℚ) / (2 : ℚ) ^ P - gsSqS B j (by omega) sh2| ≤
          eps * gsSqS B j (by omega) sh2 := by
        calc _ ≤ (S1 * G_sqrt * (6 / 5 : ℚ) ^ j) * ((G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2) :=
              mul_le_mul hM_bd hD_e (abs_nonneg _) (by positivity)
          _ = (G j * G_sqrt * ((37 / 10 : ℚ) ^ j * (6 / 5 : ℚ) ^ j) * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by ring
          _ ≤ eps * gsSqS B j (by omega) sh2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by have := inv.hG_ge1 j; positivity)) (by linarith only [hS1])) hP_pos.le) hgs_j.le
      calc _ ≤ |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| +
            |gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2| * |(D j : ℚ) / (2 : ℚ) ^ P - gsSqS B j (by omega) sh2| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ eps * gsSqS B j (by omega) sh2 + eps * gsSqS B j (by omega) sh2 := add_le_add (by linarith only [hR_e]) ht2
        _ = 2 * eps * gsSqS B j (by omega) sh2 := by ring
    have hrat : |((R_row j : ℚ) / (2 : ℚ) ^ P) / ((D j : ℚ) / (2 : ℚ) ^ P) - gsMuQ B i j hi (by omega)| ≤
        (2 / (9999 / 10000 : ℚ)) * eps := by
      have hmeq : gsMuQ B i j hi (by omega) = gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2 := by
        rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne']
      rw [hmeq]
      have hrew : ((R_row j : ℚ) / (2 : ℚ) ^ P) / ((D j : ℚ) / (2 : ℚ) ^ P) - gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2 =
          (((R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2) -
            (gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2) * ((D j : ℚ) / (2 : ℚ) ^ P - gsSqS B j (by omega) sh2)) /
            ((D j : ℚ) / (2 : ℚ) ^ P) := by
        have hgne : gsSqS B j (by omega) sh2 ≠ 0 := hgs_j.ne'
        have hDj_ne : (D j : ℚ) ≠ 0 := fun h => hdh_pos.ne' (by simp only [h, zero_div])
        field_simp [hgne, hDj_ne, hP_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hdh_pos, div_le_iff₀ hdh_pos]
      have hmul : (2 / (9999 / 10000 : ℚ)) * eps * ((9999 / 10000 : ℚ) * gsSqS B j (by omega) sh2) = 2 * eps * gsSqS B j (by omega) sh2 := by ring
      exact hnum_bd.trans (hmul.symm.le.trans (mul_le_mul_of_nonneg_left hD.1 (by positivity)))
    refine ⟨hR_err, ?_⟩
    rw [hMU_def j hj]
    by_cases hj0 : j = 0
    · subst hj0
      have hR0_z : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using hR_def 0 hj
      have hR0Q : (R_row 0 : ℚ) / (2 : ℚ) ^ P = gsRS B i 0 hi (by omega) sh2 := by
        have hch0 := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch0
        rw [hR0_z, hch0, gram_shift_div_pow hsh2]
      have hD0_eq := inv.hD0_exact (by omega : 0 < i)
      have hmeq : ((R_row 0 : ℚ) / (2 : ℚ) ^ P) / ((D 0 : ℚ) / (2 : ℚ) ^ P) = gsMuQ B i 0 hi (by omega) := by
        rw [hR0Q, hD0_eq, gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne']
      rw [hmeq] at hfl
      have h1_le : (1 : ℚ) ≤ G 0 * G_sqrt * (9 / 2 : ℚ) ^ 0 * S1 := by
        rw [pow_zero, mul_one]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (inv.hG_ge1 0) hGsq_ge1) hS1
      exact hfl.trans ((div_le_div_of_nonneg_right (by linarith only [h1_le] : (1 : ℚ) ≤ 3 * (G 0 * G_sqrt * (9 / 2 : ℚ) ^ 0 * S1)) hP_pos.le).trans_eq (by dsimp only [eps]; ring))
    · have hj1 : 1 ≤ j := by omega
      have h1P' : 1 / (2 : ℚ) ^ P ≤ (99 / 100 : ℚ) * eps := by
        have hp : (9 / 2 : ℚ) ≤ G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 := by
          have ha : (1 : ℚ) ≤ G j * G_sqrt := one_le_mul_of_one_le_of_one_le (inv.hG_ge1 j) hGsq_ge1
          have hb : (9 / 2 : ℚ) ≤ (9 / 2 : ℚ) ^ j := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) hj1
          calc (9 / 2 : ℚ) = 1 * (9 / 2 : ℚ) * 1 := by ring
            _ ≤ (G j * G_sqrt) * (9 / 2 : ℚ) ^ j * S1 := mul_le_mul (mul_le_mul ha hb (by norm_num) (by positivity)) hS1 (by norm_num) (by positivity)
        rw [show (99 / 100 : ℚ) * eps = ((99 / 100 : ℚ) * (G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1)) / (2 : ℚ) ^ P by dsimp only [eps]; ring]
        exact div_le_div_of_nonneg_right (by linarith only [hp]) hP_pos.le
      have htri := abs_add_le ((((R_row j * (2 : Int) ^ P) / D j : Int) : ℚ) / (2 : ℚ) ^ P - ((R_row j : ℚ) / (2 : ℚ) ^ P) / ((D j : ℚ) / (2 : ℚ) ^ P))
        (((R_row j : ℚ) / (2 : ℚ) ^ P) / ((D j : ℚ) / (2 : ℚ) ^ P) - gsMuQ B i j hi (by omega))
      rw [sub_add_sub_cancel] at htri
      have hc : (99 / 100 : ℚ) + 2 / (9999 / 10000 : ℚ) ≤ 3 := by norm_num
      linarith only [htri, hfl, hrat, h1P', mul_le_mul_of_nonneg_right hc heps_nn]

/-- Tight stepwise invariant for 1-pass backward size-reduction (`B = 37/10`, `M = 27/20`). -/
structure FPSizeRedInvTight {k : Nat} (B0 B_cur : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (MU_cur : Nat → Int) (i rem P : Nat) (hi : i < k) (S1 G_max G_sqrt : ℚ) : Prop where
  hrem : rem ≤ i
  hlat : SameRowLat B_cur B0
  hdet : (Matrix.of B_cur).det = (Matrix.of B0).det
  hpref : ∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B0 ⟨a, by omega⟩
  hred : ∀ t, rem ≤ t → ∀ (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 501 / 1000
  hmag : ∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤
    (8 / 5 : ℚ) ^ (i - rem) * (S1 * G_sqrt * (6 / 5 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      3 * (G_max * G_sqrt * (9 / 2 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
        (9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ (i - rem) - 1) * (S1 * G_sqrt * (6 / 5 : ℚ) ^ i + 2) *
          (G_max * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P)

/-- Tight single backward size-reduction step (`hP_unred : 6000 * G k * G_sqrt * (9/2)^k * S1 ≤ 2^P`). -/
theorem fp_size_reduce_step_tight {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvTight B0 MU D i P sh2 alpha G) (hi : i < k) (hP1 : 1 ≤ P)
    (hS1 : 1 ≤ S1) (hGsq_ge1 : 1 ≤ G_sqrt)
    (hP_unred : 6000 * G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (sri : FPSizeRedInvTight B0 B_cur MU MU_cur i (j + 1) P hi S1 (G k) G_sqrt) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1) ∧
    FPSizeRedInvTight B0 B_next MU MU_next i j P hi S1 (G k) G_sqrt := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hGk_pos : 0 < G k := by linarith only [inv.hG_ge1 k]
  have hGsq_pos : 0 < G_sqrt := by linarith only [hGsq_ge1]
  let U0 : ℚ := S1 * G_sqrt * (6 / 5 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * G_sqrt * (6 / 5 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hSG : (1 : ℚ) ≤ S1 * G_sqrt := one_le_mul_of_one_le_of_one_le hS1 hGsq_ge1
    have hmul : (1 : ℚ) ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ i := one_le_mul_of_one_le_of_one_le hSG h65
    dsimp only [U0]; linarith only [hmul]
  have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
  have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B0 j l (by omega) (by omega) := by
    have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
      intro t; induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht; funext r
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only; rw [congrFun (sri.hpref t ht) r]; congr 1
        refine Finset.sum_congr rfl fun u _ => by
          have hu := iht u.val u.isLt (by omega)
          have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
            funext c; rw [congrFun (sri.hpref t ht) c]
          simp only [hu, hru]
    intro l hl; unfold gsMuQ; rw [hb_same l (by omega)]
    have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B0 ⟨j, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (sri.hpref j hji) r]
    rw [hrj]
  let m : Nat := i - (j + 1)
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 1 / 1000 := fun l hl => by
    have hel := sri.herr l hl
    have h85_le : (8 / 5 : ℚ) ^ m - 1 ≤ (8 / 5 : ℚ) ^ m := by linarith
    have hm_l : (8 / 5 : ℚ) ^ m * (37 / 10 : ℚ) ^ l ≤ (37 / 10 : ℚ) ^ (i - 1) := by
      calc _ ≤ (37 / 10 : ℚ) ^ m * (37 / 10 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (37 / 10 : ℚ) ^ (m + l) := (pow_add _ m l).symm
        _ ≤ (37 / 10 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h37i : (37 / 10 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i ≤ (10 / 37 : ℚ) * (9 / 2 : ℚ) ^ i := by
      have hi_eq : (37 / 10 : ℚ) ^ i = (37 / 10 : ℚ) * (37 / 10 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      have h45 : (37 / 10 : ℚ) ^ i * (6 / 5 : ℚ) ^ i ≤ (9 / 2 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      calc (37 / 10 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i
          = (10 / 37 : ℚ) * ((37 / 10 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) := by rw [hi_eq]; ring
        _ ≤ (10 / 37 : ℚ) * (9 / 2 : ℚ) ^ i := mul_le_mul_of_nonneg_left h45 (by norm_num)
    have ht1 : 3 * (G k * G_sqrt * (9 / 2 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 3 * (G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 / (2 : ℚ) ^ P) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)) (by linarith only [hS1])) hP_pos.le) (by norm_num)
    have ht2 : (9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        3 * (G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 / (2 : ℚ) ^ P) := by
      calc _ ≤ (9 / 4 : ℚ) * (8 / 5 : ℚ) ^ m * U0 * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h85_le (by norm_num)) hU0_pos.le) (by positivity)
        _ = (9 / 4 : ℚ) * U0 * ((8 / 5 : ℚ) ^ m * (37 / 10 : ℚ) ^ l) * (G k / (2 : ℚ) ^ P) := by ring
        _ ≤ (9 / 4 : ℚ) * (3 * S1 * G_sqrt * (6 / 5 : ℚ) ^ i) * (37 / 10 : ℚ) ^ (i - 1) * (G k / (2 : ℚ) ^ P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hU0_le (by norm_num)) hm_l (by positivity) (by positivity)) (by positivity)
        _ = (27 / 4 : ℚ) * ((37 / 10 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i) * (G k * G_sqrt * S1 / (2 : ℚ) ^ P) := by ring
        _ ≤ (27 / 4 : ℚ) * ((10 / 37 : ℚ) * (9 / 2 : ℚ) ^ i) * (G k * G_sqrt * S1 / (2 : ℚ) ^ P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h37i (by norm_num)) (by positivity)
        _ ≤ 3 * ((9 / 2 : ℚ) ^ k) * (G k * G_sqrt * S1 / (2 : ℚ) ^ P) :=
            mul_le_mul_of_nonneg_right (by
              have h1 : (27 / 4 : ℚ) * (10 / 37 : ℚ) ≤ 3 := by norm_num
              have h2 : (9 / 2 : ℚ) ^ i ≤ (9 / 2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
              calc _ = ((27 / 4 : ℚ) * (10 / 37 : ℚ)) * (9 / 2 : ℚ) ^ i := by ring
                _ ≤ 3 * (9 / 2 : ℚ) ^ k := mul_le_mul h1 h2 (by positivity) (by norm_num)) (by positivity)
        _ = 3 * (G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 / (2 : ℚ) ^ P) := by ring
    have h6000 : 6 * (G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith only [hP_unred]
    linarith only [hel, ht1, ht2, h6000]
  set q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
  have hP2_pos : (0 : Int) < (2 : Int) ^ P := pow_pos (by decide) P
  have hP_half : (2 : Int) ^ P = 2 * (2 : Int) ^ (P - 1) := by conv_lhs => rw [show P = (P - 1) + 1 by omega]; rw [pow_succ']
  have hq_err : |(q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P| ≤ 1 / 2 := by
    have hdm := Int.mul_ediv_add_emod (MU_cur j + (2 : Int) ^ (P - 1)) ((2 : Int) ^ P)
    have hr0 := Int.emod_nonneg (MU_cur j + (2 : Int) ^ (P - 1)) hP2_pos.ne'
    have hr1 := Int.emod_lt_of_pos (MU_cur j + (2 : Int) ^ (P - 1)) hP2_pos
    have hcast : ((MU_cur j : ℚ) + (2 : ℚ) ^ (P - 1)) = (q : ℚ) * (2 : ℚ) ^ P + (((MU_cur j + (2 : Int) ^ (P - 1)) % (2 : Int) ^ P : Int) : ℚ) := by
      have h' : MU_cur j + (2 : Int) ^ (P - 1) = q * (2 : Int) ^ P + (MU_cur j + (2 : Int) ^ (P - 1)) % (2 : Int) ^ P := by
        dsimp only [q]; rw [mul_comm _ ((2 : Int) ^ P)]; exact hdm.symm
      exact_mod_cast h'
    have hphQ : (2 : ℚ) ^ P = 2 * (2 : ℚ) ^ (P - 1) := by exact_mod_cast hP_half
    have hr0Q : (0 : ℚ) ≤ (((MU_cur j + (2 : Int) ^ (P - 1)) % (2 : Int) ^ P : Int) : ℚ) := by exact_mod_cast hr0
    have hr1Q : (((MU_cur j + (2 : Int) ^ (P - 1)) % (2 : Int) ^ P : Int) : ℚ) < (2 : ℚ) ^ P := by exact_mod_cast hr1
    rw [abs_le]; constructor <;> rw [← mul_le_mul_iff_left₀ hP_pos]
    · have : (q : ℚ) * (2 : ℚ) ^ P - (MU_cur j : ℚ) = (2 : ℚ) ^ (P - 1) - (((MU_cur j + (2 : Int) ^ (P - 1)) % (2 : Int) ^ P : Int) : ℚ) := by linarith only [hcast]
      have hL : (-(1 / 2 : ℚ)) * (2 : ℚ) ^ P = -((2 : ℚ) ^ (P - 1)) := by rw [hphQ]; ring
      have hR : ((q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P = (q : ℚ) * (2 : ℚ) ^ P - (MU_cur j : ℚ) := by field_simp [hP_pos.ne']
      linarith only [this, hL, hR, hr1Q, hphQ]
    · have : (q : ℚ) * (2 : ℚ) ^ P - (MU_cur j : ℚ) = (2 : ℚ) ^ (P - 1) - (((MU_cur j + (2 : Int) ^ (P - 1)) % (2 : Int) ^ P : Int) : ℚ) := by linarith only [hcast]
      have hL : (1 / 2 : ℚ) * (2 : ℚ) ^ P = (2 : ℚ) ^ (P - 1) := by rw [hphQ]; ring
      have hR : ((q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P = (q : ℚ) * (2 : ℚ) ^ P - (MU_cur j : ℚ) := by field_simp [hP_pos.ne']
      linarith only [this, hL, hR, hr0Q]
  have h85_mul : (8 / 5 : ℚ) ^ m * U0 ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 := by
    have hp : (8 / 5 : ℚ) ^ m * (6 / 5 : ℚ) ^ i ≤ (48 / 25 : ℚ) ^ i := by
      have hm_le : (8 / 5 : ℚ) ^ m ≤ (8 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ (8 / 5 : ℚ) ^ i * (6 / 5 : ℚ) ^ i := mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (48 / 25 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc _ ≤ (8 / 5 : ℚ) ^ m * (3 * S1 * G_sqrt * (6 / 5 : ℚ) ^ i) := mul_le_mul_of_nonneg_left hU0_le (by positivity)
      _ = 3 * ((8 / 5 : ℚ) ^ m * (6 / 5 : ℚ) ^ i) * G_sqrt * S1 := by ring
      _ ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hGsq_pos.le) (by linarith only [hS1])
  have hMU_bnd : ∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 := fun l hl => by
    have htri := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) (gsMuQ B_cur i l hi (by omega))
    rw [sub_add_cancel] at htri
    have h1 := herr_small l hl; have h2 := sri.hmag l hl
    have hle : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ (8 / 5 : ℚ) ^ m * U0 := by linarith only [htri, h1, h2]
    exact hle.trans h85_mul
  have hq_le : |(q : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 := by
    have htri := abs_add_le ((q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
      ((MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega))
    have htri2 := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
    rw [sub_add_sub_cancel] at htri; rw [sub_add_cancel] at htri2
    have h1 := herr_small j (Nat.lt_succ_self j); have h2 := sri.hmag j (Nat.lt_succ_self j)
    have hle : |(q : ℚ)| ≤ (8 / 5 : ℚ) ^ m * U0 := by linarith only [htri, htri2, hq_err, h1, h2]
    exact hle.trans h85_mul
  set B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q
  set MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
  have hne_ij : (⟨i, hi⟩ : Fin k) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨hq_le, hMU_bnd, by omega, sameRowLat_trans (sameRowLat_rowUpdate B_cur hne_ij q).symm sri.hlat,
    by rw [det_rowUpdate B_cur hne_ij q, sri.hdet],
    fun a ha => by
      have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      funext c; change rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q ⟨a, by omega⟩ c = B0 ⟨a, by omega⟩ c
      unfold rowUpdate; rw [ite_eq_right hne]; exact congrFun (sri.hpref a ha) c,
    ?_, ?_, ?_⟩
  · intro t hjt ht2
    rw [gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q]
    by_cases hlt : j < t
    · simp only [hlt, ↓reduceIte]; exact sri.hred t (by omega) ht2
    · have heq : t = j := by omega
      subst heq; simp only [lt_irrefl, ↓reduceIte]
      have htri := abs_add_le (gsMuQ B_cur i t hi (by omega) - (MU_cur t : ℚ) / (2 : ℚ) ^ P) ((MU_cur t : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
      rw [sub_add_sub_cancel] at htri
      have hc1 := abs_sub_comm (gsMuQ B_cur i t hi (by omega)) ((MU_cur t : ℚ) / (2 : ℚ) ^ P)
      have hc2 := abs_sub_comm ((MU_cur t : ℚ) / (2 : ℚ) ^ P) (q : ℚ)
      linarith only [htri, hc1, hc2, hq_err, herr_small t (Nat.lt_succ_self t)]
  · intro l hl
    rw [gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q]
    simp only [show ¬(j < l) by omega, show ¬(l = j) by omega, ↓reduceIte]
    rw [hsub_mu_j l hl]
    have hmu_jl := inv.hmu j l hji hl
    have hq_abs : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega)| + 3 / 5 := by
      have htri := abs_add_le ((q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P) ((MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega))
      have htri2 := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rw [sub_add_sub_cancel] at htri; rw [sub_add_cancel] at htri2
      linarith only [htri, htri2, hq_err, herr_small j (Nat.lt_succ_self j)]
    have hmag_l := sri.hmag l (by omega); have hmag_j := sri.hmag j (Nat.lt_succ_self j)
    have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| ≤
        |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| := by
      rw [← abs_mul]; exact abs_sub _ _
    have hp : (8 / 5 : ℚ) ^ (i - j) = (8 / 5 : ℚ) * (8 / 5 : ℚ) ^ m := by
      rw [show i - j = m + 1 by omega, pow_succ']
    have hprod : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ (3 / 5 : ℚ) * ((8 / 5 : ℚ) ^ m * U0) := by
      have h1 : |(q : ℚ)| ≤ (8 / 5 : ℚ) ^ m * U0 := by linarith only [hq_abs, hmag_j]
      exact (mul_le_mul h1 (hmu_jl.trans (by norm_num : (501 / 1000 : ℚ) ≤ 3 / 5)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hp]; linarith only [htri, hmag_l, hprod]
  · intro l hl
    rw [ite_eq_left hl]
    rw [gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q]
    simp only [show ¬(j < l) by omega, show ¬(l = j) by omega, ↓reduceIte]
    rw [hsub_mu_j l hl]
    have hrew : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P - (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)) =
        ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) - (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)) := by
      push_cast; ring
    rw [hrew]
    have htri := abs_sub ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) ((q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)))
    rw [abs_mul] at htri
    have hMU_err := inv.hMU_err j l hji hl
    have hGl : G l ≤ G k := inv.hG_le l (by omega)
    have hq_U : |(q : ℚ)| ≤ (8 / 5 : ℚ) ^ m * U0 := by
      have h1 := abs_add_le ((q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P) ((MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega))
      have h2 := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rw [sub_add_sub_cancel] at h1; rw [sub_add_cancel] at h2
      linarith only [h1, h2, hq_err, herr_small j (Nat.lt_succ_self j), sri.hmag j (Nat.lt_succ_self j)]
    have hprod : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
        ((27 / 20 : ℚ) * ((8 / 5 : ℚ) ^ m * U0)) * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) := by
      calc _ ≤ ((8 / 5 : ℚ) ^ m * U0) * ((27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul hq_U (hMU_err.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGl (by positivity)) hP_pos.le) (by norm_num)))
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have htele : (9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) + (27 / 20 : ℚ) * (8 / 5 : ℚ) ^ m = (9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ (i - j) - 1) := by
      rw [show i - j = m + 1 by omega, pow_succ']; ring
    have hel := sri.herr l (by omega)
    have hcomb : (9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) +
        (27 / 20 : ℚ) * ((8 / 5 : ℚ) ^ m * U0) * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) =
        (9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ (i - j) - 1) * U0 * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) := by
      calc _ = ((9 / 4 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) + (27 / 20 : ℚ) * (8 / 5 : ℚ) ^ m) * U0 * (G k * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ P) := by ring
        _ = _ := by rw [htele]
    linarith only [htri, hel, hprod, hcomb]

/-- Tight Lovász test soundness (`FPCholeskyInvTight`). -/
theorem fp_lovasz_sound_tight {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {mu_hat r_hat : Int}
    (inv : FPCholeskyInvTight B MU D i P sh2 alpha G) (hi1 : 1 ≤ i) (hi : i < k)
    (hG_eq : G i = G (i - 1))
    (hmu_i : |gsMuQ B i (i - 1) hi (by omega)| ≤ 501 / 1000)
    (hR_err : |(r_hat : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
      (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2)
    (hMU_err : |(mu_hat : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      (27 / 20 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P)) :
    let d_prev := D (i - 1)
    let lhs := 100 * (r_hat + (((mu_hat * mu_hat) / (2 : Int) ^ P) * d_prev) / (2 : Int) ^ P)
    let rhs := 99 * d_prev
    (lhs < rhs → gsSqQ B i hi + gsMuQ B i (i - 1) hi (by omega) ^ 2 * gsSqQ B (i - 1) (by omega) <
      (991 / 1000 : ℚ) * gsSqQ B (i - 1) (by omega)) ∧
    (rhs ≤ lhs → gsSqS B (i - 1) (by omega) sh2 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B i hi sh2 * G i ∧
      |(r_hat : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
        (G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hgs_p := gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2
  have hgs_i := gsSqS_pos B inv.hdet hi sh2
  have hGim1_pos : 0 < G (i - 1) := by linarith only [inv.hG_ge1 (i - 1)]
  set eps : ℚ := G (i - 1) * (37 / 10 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P
  have heps_sm : eps ≤ 1 / 10000 := by
    dsimp only [eps]; rw [div_le_div_iff₀ hP_pos (by norm_num)]
    have hmul := mul_le_mul (inv.hG_le (i - 1) (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : i - 1 ≤ k))
      (by positivity) (by linarith only [inv.hG_ge1 k])
    linarith only [hmul, inv.hG_big]
  have hmu_sq_err : |(((((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P -
      gsMuQ B i (i - 1) hi (by omega) ^ 2 * gsSqS B (i - 1) (by omega) sh2| ≤ (5 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
    have hpt1 := t_prod_term_err mu_hat mu_hat (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    have hmu_abs : |(mu_hat : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
      have htri := abs_add_le ((mu_hat : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega))
      rw [sub_add_cancel] at htri; linarith only [htri, hMU_err, heps_sm, hmu_i]
    have hlow := t_gen_lower inv (by omega : i - 1 < i)
    have h1P : 1 / (2 : ℚ) ^ P ≤ (1 / 10000 : ℚ) := by
      have h1 : (1 : ℚ) ≤ G (i - 1) * (37 / 10 : ℚ) ^ (i - 1) := one_le_mul_of_one_le_of_one_le (inv.hG_ge1 _) (one_le_pow₀ (by norm_num))
      exact (div_le_div_of_nonneg_right h1 hP_pos.le).trans heps_sm
    have hsq_e : |(((mu_hat * mu_hat) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega) ^ 2| ≤ 3 / 10000 := by
      rw [sq]
      calc _ ≤ |(mu_hat : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| * |gsMuQ B i (i - 1) hi (by omega)| +
            |(mu_hat : ℚ) / (2 : ℚ) ^ P| * |(mu_hat : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| + 1 / (2 : ℚ) ^ P := hpt1
        _ ≤ ((27 / 20 : ℚ) * eps) * (501 / 1000) + (502 / 1000) * ((27 / 20 : ℚ) * eps) + 1 / (2 : ℚ) ^ P :=
            add_le_add (add_le_add (mul_le_mul hMU_err hmu_i (abs_nonneg _) (by positivity))
              (mul_le_mul hmu_abs hMU_err (abs_nonneg _) (by norm_num))) le_rfl
        _ ≤ 3 / 10000 := by linarith only [heps_sm, h1P]
    have hpt2 := t_prod_term_err ((mu_hat * mu_hat) / (2 : Int) ^ P) (D (i - 1)) (gsMuQ B i (i - 1) hi (by omega) ^ 2) (gsSqS B (i - 1) (by omega) sh2) P
    have hsq_abs : |(((mu_hat * mu_hat) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P| ≤ 1 := by
      have htri := abs_add_le ((((mu_hat * mu_hat) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega) ^ 2) (gsMuQ B i (i - 1) hi (by omega) ^ 2)
      rw [sub_add_cancel] at htri
      have hmsq : |gsMuQ B i (i - 1) hi (by omega) ^ 2| ≤ 1 / 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith only [hmu_i, abs_nonneg (gsMuQ B i (i - 1) hi (by omega))]
      linarith only [htri, hsq_e, hmsq]
    have h1P_gs : 1 / (2 : ℚ) ^ P ≤ (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
      have ha : (136 / 100 : ℚ) ^ (i - 1) ≤ (37 / 10 : ℚ) ^ (i - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hb : alpha ^ (i - 1) ≤ (37 / 10 : ℚ) ^ (i - 1) := (pow_le_pow_left₀ (by linarith only [inv.halpha_ge]) inv.halpha_le _).trans ha
      have h1 : (1 : ℚ) ≤ (G (i - 1) * (37 / 10 : ℚ) ^ (i - 1)) * gsSqS B (i - 1) (by omega) sh2 := by
        have := mul_le_mul_of_nonneg_right hb (mul_nonneg hgs_p.le hGim1_pos.le); linarith only [hlow, this]
      calc 1 / (2 : ℚ) ^ P ≤ ((G (i - 1) * (37 / 10 : ℚ) ^ (i - 1)) * gsSqS B (i - 1) (by omega) sh2) / (2 : ℚ) ^ P := div_le_div_of_nonneg_right h1 hP_pos.le
        _ = eps * gsSqS B (i - 1) (by omega) sh2 := by dsimp only [eps]; ring
        _ ≤ (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := mul_le_mul_of_nonneg_right heps_sm hgs_p.le
    have hDe := (inv.hD_err (i - 1) (by omega)).trans (mul_le_mul_of_nonneg_right heps_sm hgs_p.le)
    rw [abs_of_pos hgs_p] at hpt2
    have hm2 : |(mu_hat * mu_hat / (2 : Int) ^ P : Int) / (2 : ℚ) ^ P| * |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqS B (i - 1) (by omega) sh2| ≤
        (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
      calc _ ≤ 1 * ((1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2) :=
            mul_le_mul hsq_abs hDe (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    linarith only [hpt2, mul_le_mul_of_nonneg_right hsq_e hgs_p.le, hm2, h1P_gs, hgs_p]
  have hRe : |(r_hat : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤ (3 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
    have hi_e : G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P = (37 / 10 : ℚ) * eps := by
      have hi_p : (37 / 10 : ℚ) ^ i = (37 / 10 : ℚ) ^ (i - 1) * (37 / 10 : ℚ) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      dsimp only [eps]; rw [hi_p]; ring
    rw [hi_e] at hR_err
    have h3 : (73 / 100 : ℚ) * ((37 / 10 : ℚ) * eps) ≤ 3 / 10000 := by linarith only [heps_sm]
    exact hR_err.trans (mul_le_mul_of_nonneg_right h3 hgs_p.le)
  have hDe : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqS B (i - 1) (by omega) sh2| ≤ (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 :=
    (inv.hD_err (i - 1) (by omega)).trans (mul_le_mul_of_nonneg_right heps_sm hgs_p.le)
  have hsh_pos : (0 : ℚ) < (2 : ℚ) ^ sh2 := by positivity
  constructor
  · intro hlt
    have hltQ : ((r_hat : ℚ) / (2 : ℚ) ^ P) + (((((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P <
        (99 / 100 : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have h1 : ((100 * (r_hat + (((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P) : Int) : ℚ) < ((99 * D (i - 1) : Int) : ℚ) := by exact_mod_cast hlt
      have h2 := (div_lt_div_iff_of_pos_right hP_pos).mpr h1
      have hL : ((100 * (r_hat + (((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P =
          100 * (((r_hat : ℚ) / (2 : ℚ) ^ P) + (((((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P) := by
        rw [Int.cast_mul, Int.cast_add, Int.cast_ofNat]; ring
      have hR : ((99 * D (i - 1) : Int) : ℚ) / (2 : ℚ) ^ P = 99 * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
        rw [Int.cast_mul, Int.cast_ofNat]; ring
      linarith only [h2, hL, hR]
    have hS : gsSqS B i hi sh2 + gsMuQ B i (i - 1) hi (by omega) ^ 2 * gsSqS B (i - 1) (by omega) sh2 <
        (991 / 1000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
      have hDe_hi : (99 / 100 : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
          (99 / 100 : ℚ) * (gsSqS B (i - 1) (by omega) sh2 + (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2) :=
        mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hDe).2]) (by norm_num)
      linarith only [hltQ, hDe_hi, (abs_le.mp hRe).1, (abs_le.mp hmu_sq_err).1, hgs_p]
    unfold gsSqS at hS
    have hmul := mul_lt_mul_of_pos_right hS hsh_pos
    field_simp [hsh_pos.ne'] at hmul; linarith only [hmul]
  · intro hge
    have hgeQ : (99 / 100 : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((r_hat : ℚ) / (2 : ℚ) ^ P) + (((((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P := by
      have h1 : ((99 * D (i - 1) : Int) : ℚ) ≤ ((100 * (r_hat + (((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P) : Int) : ℚ) := by exact_mod_cast hge
      have h2 := div_le_div_of_nonneg_right h1 hP_pos.le
      have hL : ((100 * (r_hat + (((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P =
          100 * (((r_hat : ℚ) / (2 : ℚ) ^ P) + (((((mu_hat * mu_hat) / (2 : Int) ^ P) * D (i - 1)) / (2 : Int) ^ P : Int) : ℚ) / (2 : ℚ) ^ P) := by
        rw [Int.cast_mul, Int.cast_add, Int.cast_ofNat]; ring
      have hR : ((99 * D (i - 1) : Int) : ℚ) / (2 : ℚ) ^ P = 99 * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
        rw [Int.cast_mul, Int.cast_ofNat]; ring
      linarith only [h2, hL, hR]
    have hmu_sq : gsMuQ B i (i - 1) hi (by omega) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_i 2
    have hlov_r : gsSqS B (i - 1) (by omega) sh2 ≤ (136 / 100 : ℚ) * gsSqS B i hi sh2 := by
      have h1 : (987 / 1000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 ≤
          gsSqS B i hi sh2 + (501 / 1000 : ℚ) ^ 2 * gsSqS B (i - 1) (by omega) sh2 := by
        have hDe_lo : (99 / 100 : ℚ) * (gsSqS B (i - 1) (by omega) sh2 - (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2) ≤
            (99 / 100 : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) :=
          mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hDe).1]) (by norm_num)
        linarith only [hgeQ, hDe_lo, (abs_le.mp hRe).2, (abs_le.mp hmu_sq_err).2,
          mul_le_mul_of_nonneg_right hmu_sq hgs_p.le, hgs_p]
      have h2 : (987 / 1000 - (501 / 1000) ^ 2 : ℚ) * gsSqS B (i - 1) (by omega) sh2 ≤ gsSqS B i hi sh2 := by linarith only [h1]
      have h3 : (100 / 136 : ℚ) ≤ 987 / 1000 - (501 / 1000) ^ 2 := by norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 hgs_p.le
      linarith only [h2, h4]
    have hlovG : gsSqS B (i - 1) (by omega) sh2 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B i hi sh2 * G i := by
      rw [hG_eq]; linarith only [mul_le_mul_of_nonneg_right hlov_r hGim1_pos.le]
    refine ⟨hlovG, ?_⟩
    calc |(r_hat : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2|
        ≤ (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := hR_err
      _ = (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)) := by ring
      _ ≤ (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * ((136 / 100 : ℚ) * gsSqS B i hi sh2 * G i) :=
          mul_le_mul_of_nonneg_left hlovG (by positivity)
      _ = ((73 / 100 : ℚ) * (136 / 100 : ℚ)) * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2) := by ring
      _ ≤ 1 * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [inv.hG_ge1 i]) (by positivity)) hP_pos.le) hgs_i.le)
      _ = _ := one_mul _

end Submission.Step0
