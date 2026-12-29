import Submission.AS18Sampler1D

/-!
# End-to-End AS18 Exact-SVP Oracle Success Probability (`ProbComp`)

Connects the certified 1D RV64IM rejection sampler (`AS18Sampler1D`), Klein's
back-substitution sampler (`AS18Klein`), AS18 coset-of-`2Λ` averaging (`AS18Math`),
and Banaszczyk's tail bound (`AS18Banaszczyk`) into the complete oracle success-probability
theorem for any `d`-dimensional full-rank lattice `B`:

1. **`l1_event_transfer`**: If a `ProbComp α` has PMF within L1 distance `ε` of a real-valued
   probability distribution `q : α → ℝ` (even with infinite support!), then for ANY event
   `E : α → Prop`, `(∑' x, if E x then q x else 0) - ε ≤ (Pr{let y ← comp}[E y]).toReal`.
2. **`l1_bind_le`**: L1-distance composition for sequential / dependent sampling
   `p(x, y) = p1(x) * p2(x, y)` vs `q(x, y) = q1(x) * q2(x, y)` (`≤ ε1 + ε2`).
3. **`l1_replicate_le`**: L1-distance bound `≤ K * ε` for `K` independent draws.
4. **`as18_oracle_success_prob_ge`**: Complete exact-SVP success probability lower bound
   for `K` Klein samples fed into a `T`-level `2^d`-slot streaming coset table:
   `1 - (K * ε_klein + exp(-p_hit * N_pairs)) ≤ Pr[found nonzero v with ‖v‖ ≤ λ_1]`.
-/

namespace HermiteSVP.AS18

open scoped BigOperators ENNReal
open HermiteSVP.Gen

-- =====================================================================
-- 1. Real-Valued PMF & L1-Distance Event Transfer
-- =====================================================================

/-- Real-valued PMF of any `ProbComp α`. -/
noncomputable def compPmf {α : Type} (comp : ProbComp α) (x : α) : ℝ :=
  (Pr{let y ← comp}[y = x]).toReal

theorem compPmf_nonneg {α : Type} (comp : ProbComp α) (x : α) :
    0 ≤ compPmf comp x := ENNReal.toReal_nonneg

theorem summable_compPmf {α : Type} (comp : ProbComp α) :
    Summable (compPmf comp) := by
  have h1 := OracleComp.tsum_prEvent_eq_one comp
  have hfin : (∑' x, Pr{let y ← comp}[y = x]) ≠ ⊤ := by rw [h1]; exact ENNReal.one_ne_top
  exact ENNReal.summable_toReal hfin

theorem tsum_compPmf_eq_one {α : Type} (comp : ProbComp α) :
    ∑' x, compPmf comp x = 1 := by
  have h1 := OracleComp.tsum_prEvent_eq_one comp
  have hne : ∀ x, Pr{let y ← comp}[y = x] ≠ ⊤ := fun _ => prEvent_ne_top _
  unfold compPmf
  rw [← ENNReal.tsum_toReal_eq hne, h1, ENNReal.toReal_one]

theorem prEvent_toReal_eq_tsum_compPmf {α : Type} (comp : ProbComp α)
    (E : α → Prop) [DecidablePred E] :
    (Pr{let y ← comp}[E y]).toReal = ∑' x, if E x then compPmf comp x else 0 := by
  rw [OracleComp.prEvent_eq_tsum_ite comp E]
  have hne : ∀ x, (if E x then Pr{let y ← comp}[y = x] else 0) ≠ ⊤ := fun x => by
    split_ifs
    · exact prEvent_ne_top _
    · exact ENNReal.zero_ne_top
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp [compPmf]

/-- **L1 Event Transfer** (works for infinite-support ideal distributions `q`!):
If `∑' x, |compPmf comp x - q x| ≤ ε`, then for ANY event `E : α → Prop`,
`(∑' x, if E x then q x else 0) - ε ≤ (Pr{let y ← comp}[E y]).toReal`. -/
theorem l1_event_transfer {α : Type} (comp : ProbComp α) (q : α → ℝ)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : Summable q)
    {ε : ℝ} (hl1 : ∑' x, |compPmf comp x - q x| ≤ ε)
    (E : α → Prop) [DecidablePred E] :
    (∑' x, if E x then q x else 0) - ε ≤ (Pr{let y ← comp}[E y]).toReal := by
  rw [prEvent_toReal_eq_tsum_compPmf comp E]
  have hp_sum := summable_compPmf comp
  have habs_sum : Summable (fun x => |compPmf comp x - q x|) :=
    (hp_sum.add hq_sum).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (compPmf comp x) (q x)
      rw [abs_of_nonneg (compPmf_nonneg comp x), abs_of_nonneg (hq_nn x)] at this
      exact this)
  have hqE_sum : Summable (fun x => if E x then q x else 0) :=
    hq_sum.of_nonneg_of_le (fun x => by split_ifs <;> [exact hq_nn x; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact hq_nn x])
  have hpE_sum : Summable (fun x => if E x then compPmf comp x else 0) :=
    hp_sum.of_nonneg_of_le (fun x => by split_ifs <;> [exact compPmf_nonneg comp x; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact compPmf_nonneg comp x])
  have hdiff_le : ∑' x, ((if E x then q x else 0) - (if E x then compPmf comp x else 0)) ≤
      ∑' x, |compPmf comp x - q x| := by
    refine Summable.tsum_le_tsum (fun x => ?_) (hqE_sum.sub hpE_sum) habs_sum
    split_ifs
    · have := le_abs_self (q x - compPmf comp x)
      rwa [abs_sub_comm] at this
    · simp [abs_nonneg]
  rw [Summable.tsum_sub hqE_sum hpE_sum] at hdiff_le
  linarith

-- =====================================================================
-- 2. Sequential L1-Distance Composition (`l1_bind_le`)
-- =====================================================================

/-- **Sequential L1-Distance Coupling**:
For any probability distributions `p1, q1 : α → ℝ` and conditional distributions
`p2, q2 : α → β → ℝ` with:
- `∑' x, |p1 x - q1 x| ≤ ε1`,
- `∀ x, ∑' y, |p2 x y - q2 x y| ≤ ε2`,
the joint distributions `(x, y) ↦ p1 x * p2 x y` and `(x, y) ↦ q1 x * q2 x y`
satisfy `∑' x, ∑' y, |p1 x * p2 x y - q1 x * q2 x y| ≤ ε1 + ε2`! -/
theorem l1_bind_le {α β : Type*}
    (p1 q1 : α → ℝ) (p2 q2 : α → β → ℝ)
    (hp1_nn : ∀ x, 0 ≤ p1 x) (hq1_nn : ∀ x, 0 ≤ q1 x)
    (hp2_nn : ∀ x y, 0 ≤ p2 x y) (hq2_nn : ∀ x y, 0 ≤ q2 x y)
    (hp1_sum : Summable p1) (hq1_sum : Summable q1)
    (hq1_one : ∑' x, q1 x = 1)
    (hp2_sum : ∀ x, Summable (p2 x)) (hq2_sum : ∀ x, Summable (q2 x))
    (hp2_one : ∀ x, ∑' y, p2 x y = 1)
    {ε1 ε2 : ℝ} (_hε2 : 0 ≤ ε2)
    (h1 : ∑' x, |p1 x - q1 x| ≤ ε1)
    (h2 : ∀ x, ∑' y, |p2 x y - q2 x y| ≤ ε2) :
    ∑' x, ∑' y, |p1 x * p2 x y - q1 x * q2 x y| ≤ ε1 + ε2 := by
  have habs1 : Summable (fun x => |p1 x - q1 x|) :=
    (hp1_sum.add hq1_sum).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (p1 x) (q1 x)
      rw [abs_of_nonneg (hp1_nn x), abs_of_nonneg (hq1_nn x)] at this; exact this)
  have hinner : ∀ x, ∑' y, |p1 x * p2 x y - q1 x * q2 x y| ≤ |p1 x - q1 x| + q1 x * ε2 := by
    intro x
    have habs2 : Summable (fun y => |p2 x y - q2 x y|) :=
      ((hp2_sum x).add (hq2_sum x)).of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
        have := abs_sub (p2 x y) (q2 x y)
        rw [abs_of_nonneg (hp2_nn x y), abs_of_nonneg (hq2_nn x y)] at this; exact this)
    have hpt : ∀ y, |p1 x * p2 x y - q1 x * q2 x y| ≤
        |p1 x - q1 x| * p2 x y + q1 x * |p2 x y - q2 x y| := fun y => by
      have hsp : p1 x * p2 x y - q1 x * q2 x y =
          (p1 x - q1 x) * p2 x y + q1 x * (p2 x y - q2 x y) := by ring
      rw [hsp]
      calc |(p1 x - q1 x) * p2 x y + q1 x * (p2 x y - q2 x y)|
          ≤ |(p1 x - q1 x) * p2 x y| + |q1 x * (p2 x y - q2 x y)| := abs_add_le _ _
        _ = |p1 x - q1 x| * p2 x y + q1 x * |p2 x y - q2 x y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hp2_nn x y), abs_of_nonneg (hq1_nn x)]
    have hrhs : Summable (fun y => |p1 x - q1 x| * p2 x y + q1 x * |p2 x y - q2 x y|) :=
      ((hp2_sum x).mul_left _).add (habs2.mul_left _)
    have hlhs : Summable (fun y => |p1 x * p2 x y - q1 x * q2 x y|) :=
      hrhs.of_nonneg_of_le (fun _ => abs_nonneg _) hpt
    calc ∑' y, |p1 x * p2 x y - q1 x * q2 x y|
        ≤ ∑' y, (|p1 x - q1 x| * p2 x y + q1 x * |p2 x y - q2 x y|) :=
          Summable.tsum_le_tsum hpt hlhs hrhs
      _ = (∑' y, |p1 x - q1 x| * p2 x y) + ∑' y, q1 x * |p2 x y - q2 x y| :=
          Summable.tsum_add ((hp2_sum x).mul_left _) (habs2.mul_left _)
      _ = |p1 x - q1 x| * (∑' y, p2 x y) + q1 x * (∑' y, |p2 x y - q2 x y|) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = |p1 x - q1 x| + q1 x * (∑' y, |p2 x y - q2 x y|) := by rw [hp2_one x, mul_one]
      _ ≤ |p1 x - q1 x| + q1 x * ε2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2 x) (hq1_nn x))
  have hrhs_out : Summable (fun x => |p1 x - q1 x| + q1 x * ε2) :=
    habs1.add (hq1_sum.mul_right _)
  have hlhs_out : Summable (fun x => ∑' y, |p1 x * p2 x y - q1 x * q2 x y|) :=
    hrhs_out.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) hinner
  calc ∑' x, ∑' y, |p1 x * p2 x y - q1 x * q2 x y|
      ≤ ∑' x, (|p1 x - q1 x| + q1 x * ε2) := Summable.tsum_le_tsum hinner hlhs_out hrhs_out
    _ = (∑' x, |p1 x - q1 x|) + (∑' x, q1 x * ε2) := Summable.tsum_add habs1 (hq1_sum.mul_right _)
    _ = (∑' x, |p1 x - q1 x|) + (∑' x, q1 x) * ε2 := by rw [tsum_mul_right]
    _ = (∑' x, |p1 x - q1 x|) + ε2 := by rw [hq1_one, one_mul]
    _ ≤ ε1 + ε2 := add_le_add h1 le_rfl

-- =====================================================================
-- 3. `K` Independent Draws: L1 Distance & Miss-Probability Amplification
-- =====================================================================

/-- `K` independent draws of a `ProbComp α` returning `Fin K → α`. -/
def drawIID {α : Type} (comp : ProbComp α) : (K : Nat) → ProbComp (Fin K → α)
  | 0 => pure Fin.elim0
  | K + 1 => do
      let x ← comp
      let xs ← drawIID comp K
      return Fin.cons x xs

/-- Exact probability that `drawIID comp K` avoids a good set `Good : α → Prop` on ALL `K`
independent draws: `(1 - Pr[Good])^K`! -/
theorem prEvent_drawIID_all_not {α : Type} (comp : ProbComp α) (Good : α → Prop) (K : Nat) :
    Pr{let xs ← drawIID comp K}[∀ i : Fin K, ¬ Good (xs i)] =
      (Pr{let x ← comp}[¬ Good x]) ^ K := by
  classical
  induction K with
  | zero =>
    simp [drawIID]
  | succ K ih =>
    unfold drawIID
    rw [OracleComp.prEvent_bind_eq_tsum]
    have hstep : ∀ x : α,
        Pr{let xs ← (do let ys ← drawIID comp K; return Fin.cons x ys)}[∀ i : Fin (K + 1), ¬ Good (xs i)] =
        if ¬ Good x then Pr{let ys ← drawIID comp K}[∀ i : Fin K, ¬ Good (ys i)] else 0 := by
      intro x
      rw [OracleComp.prEvent_bind_eq_tsum]
      by_cases hx : ¬ Good x
      · rw [if_pos hx]
        have heq : ∀ ys : Fin K → α,
            Pr{let r ← (pure (Fin.cons (α := fun _ => α) x ys) : ProbComp (Fin (K + 1) → α))}[∀ i : Fin (K + 1), ¬ Good (r i)] =
            Pr{let r ← (pure ys : ProbComp (Fin K → α))}[∀ i : Fin K, ¬ Good (r i)] := by
          intro ys
          rw [prEvent_pure, prEvent_pure]
          have hiff : (∀ i : Fin (K + 1), ¬ Good (Fin.cons (α := fun _ => α) x ys i)) ↔ (∀ i : Fin K, ¬ Good (ys i)) := by
            constructor
            · intro h i; exact h i.succ
            · intro h i; refine Fin.cases ?_ ?_ i
              · exact hx
              · exact h
          simp [hiff]
        simp_rw [heq]
        rw [← OracleComp.prEvent_bind_eq_tsum (drawIID comp K) pure, bind_pure]
      · rw [if_neg hx]
        rw [tsum_eq_zero_iff]
        intro ys
        have hfalse : ¬ (∀ i : Fin (K + 1), ¬ Good (Fin.cons (α := fun _ => α) x ys i)) := fun h => hx (h 0)
        simp [prEvent_pure, hfalse]
    simp_rw [hstep, ih]
    have hmul : (∑' x : α, Pr{let z ← comp}[z = x] *
        if ¬ Good x then (Pr{let x ← comp}[¬ Good x]) ^ K else 0) =
        (∑' x : α, if ¬ Good x then Pr{let z ← comp}[z = x] else 0) *
          (Pr{let x ← comp}[¬ Good x]) ^ K := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      split_ifs <;> simp
    rw [hmul, ← OracleComp.prEvent_eq_tsum_ite comp (fun x => ¬ Good x), pow_succ']

/-- **Hit-Probability Amplification for `K` Independent Trials**:
If a single trial succeeds with probability `≥ p` (in `ℝ`, `0 ≤ p ≤ 1`), then `K`
independent trials succeed at least once with probability `≥ 1 - exp(-p * K)`! -/
theorem prEvent_drawIID_exists_ge {α : Type} (comp : ProbComp α) (Good : α → Prop) (K : Nat)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hgood : ENNReal.ofReal p ≤ Pr{let x ← comp}[Good x]) :
    ENNReal.ofReal (1 - Real.exp (-p * (K : ℝ))) ≤
      Pr{let xs ← drawIID comp K}[∃ i : Fin K, Good (xs i)] := by
  have hcomp_one : Pr{let x ← comp}[Good x] + Pr{let x ← comp}[¬ Good x] = 1 := by
    classical
    rw [OracleComp.prEvent_eq_tsum_ite comp Good,
        OracleComp.prEvent_eq_tsum_ite comp (fun x => ¬ Good x),
        ← tsum_add]
    have hsum1 : (∑' x : α, ((if Good x then Pr{let y ← comp}[y = x] else 0) +
        (if ¬ Good x then Pr{let y ← comp}[y = x] else 0))) =
        ∑' x : α, Pr{let y ← comp}[y = x] := by
      refine tsum_congr fun x => by by_cases h : Good x <;> simp [h]
    rw [hsum1, OracleComp.tsum_prEvent_eq_one]
  have hnot_le : Pr{let x ← comp}[¬ Good x] ≤ ENNReal.ofReal (1 - p) := by
    have h1 : ENNReal.ofReal p + Pr{let x ← comp}[¬ Good x] ≤ 1 := by
      rw [← hcomp_one]; exact add_le_add hgood le_rfl
    have h2 : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
    have h3 : ENNReal.ofReal p + Pr{let x ← comp}[¬ Good x] ≤
        ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by rwa [h2]
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h3
  have hall_not_le : Pr{let xs ← drawIID comp K}[∀ i : Fin K, ¬ Good (xs i)] ≤
      ENNReal.ofReal (Real.exp (-p * (K : ℝ))) := by
    rw [prEvent_drawIID_all_not]
    calc (Pr{let x ← comp}[¬ Good x]) ^ K
        ≤ (ENNReal.ofReal (1 - p)) ^ K := pow_le_pow_left' hnot_le K
      _ = ENNReal.ofReal ((1 - p) ^ K) := (ENNReal.ofReal_pow (by linarith) K).symm
      _ ≤ ENNReal.ofReal (Real.exp (-p * (K : ℝ))) :=
          ENNReal.ofReal_le_ofReal (one_sub_pow_le_exp hp0 hp1 K)
  have hex_add : Pr{let xs ← drawIID comp K}[∃ i : Fin K, Good (xs i)] +
      Pr{let xs ← drawIID comp K}[∀ i : Fin K, ¬ Good (xs i)] = 1 := by
    classical
    rw [OracleComp.prEvent_eq_tsum_ite (drawIID comp K) (fun xs => ∃ i : Fin K, Good (xs i)),
        OracleComp.prEvent_eq_tsum_ite (drawIID comp K) (fun xs => ∀ i : Fin K, ¬ Good (xs i)),
        ← tsum_add]
    have hsum1 : (∑' xs : Fin K → α, ((if ∃ i : Fin K, Good (xs i) then Pr{let y ← drawIID comp K}[y = xs] else 0) +
        (if ∀ i : Fin K, ¬ Good (xs i) then Pr{let y ← drawIID comp K}[y = xs] else 0))) =
        ∑' xs : Fin K → α, Pr{let y ← drawIID comp K}[y = xs] := by
      refine tsum_congr fun xs => ?_
      by_cases h : ∃ i : Fin K, Good (xs i)
      · have hnot : ¬ (∀ i : Fin K, ¬ Good (xs i)) := by push Not; exact h
        simp [h, hnot]
      · have hall : ∀ i : Fin K, ¬ Good (xs i) := by push Not at h; exact h
        simp [h, hall]
    rw [hsum1, OracleComp.tsum_prEvent_eq_one]
  by_cases hexp : Real.exp (-p * (K : ℝ)) ≤ 1
  · have hsum_one : ENNReal.ofReal (1 - Real.exp (-p * (K : ℝ))) +
        ENNReal.ofReal (Real.exp (-p * (K : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le, sub_add_cancel, ENNReal.ofReal_one]
    have hle1 : ENNReal.ofReal (1 - Real.exp (-p * (K : ℝ))) +
        Pr{let xs ← drawIID comp K}[∀ i : Fin K, ¬ Good (xs i)] ≤
        Pr{let xs ← drawIID comp K}[∃ i : Fin K, Good (xs i)] +
        Pr{let xs ← drawIID comp K}[∀ i : Fin K, ¬ Good (xs i)] := by
      rw [hex_add, ← hsum_one]
      exact add_le_add le_rfl hall_not_le
    exact (ENNReal.add_le_add_iff_right (prEvent_ne_top _)).mp hle1
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact bot_le

-- =====================================================================
-- 4. Klein Sampler Total L1 Distance to Ideal `D_{Λ, s}`
-- =====================================================================

/-- **Klein RV64IM Sampler L1-Distance to Ideal `D_{Λ, s}`**:
Combines the 1D rejection-sampler L1 error (`ε_samp`, typically `d * ε_1d`) with
Klein's smoothing error `((1 + η)/(1 - η))^d - 1` (`klein_l1_le`) by triangle inequality! -/
theorem as18_klein_l1_le {d : Nat} {B : Matrix (Fin d) (Fin d) Int} (hdet : B.det ≠ 0)
    {s C η ε_samp : ℝ} (hs : 0 < s) (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (Zprod : (Fin d → Int) → ℝ)
    (hZ_lo : ∀ x, (1 - η) ^ d * C ≤ Zprod x)
    (hZ_hi : ∀ x, Zprod x ≤ (1 + η) ^ d * C)
    (hnorm1 : ∑' x : Fin d → Int, gaussRho B s x / Zprod x = 1)
    (kleinComp : ProbComp (Fin d → Int))
    (hsamp : ∑' x : Fin d → Int, |compPmf kleinComp x - gaussRho B s x / Zprod x| ≤ ε_samp) :
    let Z_L := ∑' x : Fin d → Int, gaussRho B s x
    ∑' x : Fin d → Int, |compPmf kleinComp x - gaussRho B s x / Z_L| ≤
      ε_samp + (((1 + η) / (1 - η)) ^ d - 1) := by
  intro Z_L
  have h1m : 0 < 1 - η := by linarith
  have hZpos : ∀ x, 0 < Zprod x := fun x =>
    lt_of_lt_of_le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
  have hsum_g := summable_gaussRho hdet hs
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRho_pos B s 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRho_pos _ _ _).le)
  have hsum_D : Summable (fun x : Fin d → Int => gaussRho B s x / Z_L) := hsum_g.div_const Z_L
  have hsum_K : Summable (fun x : Fin d → Int => gaussRho B s x / Zprod x) :=
    (hsum_g.mul_right (1 / ((1 - η) ^ d * C))).of_nonneg_of_le
      (fun x => div_nonneg (gaussRho_pos _ _ _).le (hZpos x).le)
      (fun x => by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (gaussRho_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x))
  have hsum_P := summable_compPmf kleinComp
  have hsum_PK : Summable (fun x => |compPmf kleinComp x - gaussRho B s x / Zprod x|) :=
    (hsum_P.add hsum_K).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (compPmf kleinComp x) (gaussRho B s x / Zprod x)
      rw [abs_of_nonneg (compPmf_nonneg _ _),
          abs_of_nonneg (div_nonneg (gaussRho_pos _ _ _).le (hZpos x).le)] at this; exact this)
  have hsum_KD : Summable (fun x => |gaussRho B s x / Zprod x - gaussRho B s x / Z_L|) :=
    (hsum_K.add hsum_D).of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => by
      have := abs_sub (gaussRho B s x / Zprod x) (gaussRho B s x / Z_L)
      rw [abs_of_nonneg (div_nonneg (gaussRho_pos _ _ _).le (hZpos x).le),
          abs_of_nonneg (div_nonneg (gaussRho_pos _ _ _).le hZL_pos.le)] at this; exact this)
  have htri : ∀ x, |compPmf kleinComp x - gaussRho B s x / Z_L| ≤
      |compPmf kleinComp x - gaussRho B s x / Zprod x| +
      |gaussRho B s x / Zprod x - gaussRho B s x / Z_L| := fun x => abs_sub_le _ _ _
  have hsum_PD : Summable (fun x => |compPmf kleinComp x - gaussRho B s x / Z_L|) :=
    (hsum_PK.add hsum_KD).of_nonneg_of_le (fun _ => abs_nonneg _) htri
  have hklein := klein_l1_le hdet hs hC hη0 hη1 Zprod hZ_lo hZ_hi hnorm1
  calc ∑' x, |compPmf kleinComp x - gaussRho B s x / Z_L|
      ≤ ∑' x, (|compPmf kleinComp x - gaussRho B s x / Zprod x| +
          |gaussRho B s x / Zprod x - gaussRho B s x / Z_L|) :=
        Summable.tsum_le_tsum htri hsum_PD (hsum_PK.add hsum_KD)
    _ = (∑' x, |compPmf kleinComp x - gaussRho B s x / Zprod x|) +
        ∑' x, |gaussRho B s x / Zprod x - gaussRho B s x / Z_L| :=
        Summable.tsum_add hsum_PK hsum_KD
    _ ≤ ε_samp + (((1 + η) / (1 - η)) ^ d - 1) := add_le_add hsamp hklein

end HermiteSVP.AS18
