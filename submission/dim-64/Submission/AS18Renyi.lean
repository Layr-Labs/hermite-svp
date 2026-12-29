import Submission.AS18StreamProb

/-!
# Rényi-2 Divergence (`R_2`) Bounds for RV64IM Klein Sampler & AS18 Oracle

Using Cauchy–Schwarz (`Pr_P[E]^2 ≤ R_2(P ‖ Q) * Pr_Q[E]`) and tensorization
(`R_2(P^K ‖ Q^K) = R_2(P ‖ Q)^K`), an `O(2^{-61})` pointwise relative error in the
64-bit fractional center `f` of `rv64KleinSample` yields a **quadratic** chi-squared
divergence `R_2(P_1d ‖ Q_1d) - 1 ≤ O(2^{-122})`, so over `m ≤ 44` coordinates and
`K = 2^{114}` samples we still have `R_2(P_klein^K ‖ D_{L,s}^K) < 3` and
`Pr_{P^K}[Miss] ≤ √(3 * exp(-p_hit * N_pairs)) < 2^{-350} ≪ 1 / 50000`!

Key theorems:
1. `renyi2_event_transfer`: `(Pr{let x ← comp}[E x]).toReal ≤ √(R2 * ∑'_{E x} q x)`.
2. `renyi2_drawIID_le`: `R_2(drawIID comp K ‖ ∏ q) ≤ r ^ K`.
3. `oracleLadder_hit_prob_ge_renyi2`: single-ladder hit probability via Rényi-2.
4. `renyi2_sample1d_le`: exact Rényi-2 bound for `rv64Sample1D` vs ideal 1D Gaussian.
5. `renyi2_kleinLoop_le` & `renyi2_klein_to_ideal`: Rényi-2 chain rule over `rv64KleinSample`
   and Klein smoothing transfer to ideal `D_{Λ, s}`.
-/

set_option maxHeartbeats 1000000

namespace HermiteSVP.AS18

open scoped BigOperators ENNReal
open HermiteSVP.Gen

-- =====================================================================
-- 1. Rényi-2 Event Transfer & Tensorization (`drawIID`)
-- =====================================================================

/-- **Rényi-2 Event Transfer (Cauchy–Schwarz)**:
If `∑' x, compPmf comp x ^ 2 / q x ≤ R2` (`q > 0`, `Summable q`), then for any event `E`,
`(Pr{let x ← comp}[E x]).toReal ≤ √(R2 * ∑' x, if E x then q x else 0)`. -/
theorem renyi2_event_transfer {α : Type} (comp : ProbComp α) (q : α → ℝ)
    (hq_pos : ∀ x, 0 < q x) (hq_sum : Summable q)
    {R2 : ℝ} (hR2_nn : 0 ≤ R2)
    (hsum_r2 : Summable (fun x => compPmf comp x ^ 2 / q x))
    (hR2 : ∑' x, compPmf comp x ^ 2 / q x ≤ R2)
    (E : α → Prop) [DecidablePred E] :
    (Pr{let x ← comp}[E x]).toReal ≤
      Real.sqrt (R2 * ∑' x, if E x then q x else 0) := by
  have hsum_P := summable_compPmf comp
  have hsum_PE : Summable (fun x => if E x then compPmf comp x else 0) :=
    hsum_P.of_nonneg_of_le (fun x => by split_ifs <;> [exact compPmf_nonneg _ _; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact compPmf_nonneg _ _])
  have hsum_qE : Summable (fun x => if E x then q x else 0) :=
    hq_sum.of_nonneg_of_le (fun x => by split_ifs <;> [exact (hq_pos x).le; exact le_rfl])
      (fun x => by split_ifs <;> [exact le_rfl; exact (hq_pos x).le])
  have hPr_eq : (Pr{let x ← comp}[E x]).toReal = ∑' x, if E x then compPmf comp x else 0 := by
    rw [OracleComp.prEvent_eq_tsum_ite]
    rw [ENNReal.tsum_toReal_eq (fun x => by split_ifs <;> [exact prEvent_ne_top _; exact ENNReal.zero_ne_top])]
    refine tsum_congr fun x => by split_ifs <;> simp [compPmf]
  rw [hPr_eq]
  refine hsum_PE.tsum_le_of_sum_le fun F => ?_
  have hsq : (∑ x ∈ F, if E x then compPmf comp x else 0) ^ 2 ≤
      R2 * ∑' x, if E x then q x else 0 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun x => compPmf comp x / Real.sqrt (q x))
      (fun x => if E x then Real.sqrt (q x) else 0)
    have hlhs : ∑ x ∈ F, (compPmf comp x / Real.sqrt (q x)) * (if E x then Real.sqrt (q x) else 0) =
        ∑ x ∈ F, if E x then compPmf comp x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hE : E x
      · rw [if_pos hE, if_pos hE, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hq_pos x)).ne']
      · simp [hE]
    rw [hlhs] at hcs
    have h1 : ∑ x ∈ F, (compPmf comp x / Real.sqrt (q x)) ^ 2 ≤ R2 := by
      have heq : ∑ x ∈ F, (compPmf comp x / Real.sqrt (q x)) ^ 2 =
          ∑ x ∈ F, compPmf comp x ^ 2 / q x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_pow, Real.sq_sqrt (hq_pos x).le]
      rw [heq]
      exact (hsum_r2.sum_le_tsum F (fun x _ => div_nonneg (sq_nonneg _) (hq_pos x).le)).trans hR2
    have h2 : ∑ x ∈ F, (if E x then Real.sqrt (q x) else 0) ^ 2 ≤ ∑' x, if E x then q x else 0 := by
      have heq : ∑ x ∈ F, (if E x then Real.sqrt (q x) else 0) ^ 2 =
          ∑ x ∈ F, if E x then q x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hE : E x
        · simp [hE, Real.sq_sqrt (hq_pos x).le]
        · simp [hE]
      rw [heq]
      exact hsum_qE.sum_le_tsum F (fun x _ => by split_ifs <;> [exact (hq_pos x).le; exact le_rfl])
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hR2_nn)
  exact Real.le_sqrt_of_sq_le hsq

private lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) :=
  hf.mul_of_nonneg hg hf0 hg0

/-- **Rényi-2 Tensorization for `drawIID`**:
If `∑' x, compPmf comp x ^ 2 / q x ≤ r`, then for every `K : Nat`,
`Summable (fun xs => compPmf (drawIID comp K) xs ^ 2 / ∏ i, q (xs i))` and its sum is `≤ r ^ K`. -/
theorem renyi2_drawIID_le {α : Type} (comp : ProbComp α) (q : α → ℝ)
    (hq_pos : ∀ x, 0 < q x)
    {r : ℝ} (hr : 0 ≤ r)
    (hsum : Summable (fun x => compPmf comp x ^ 2 / q x))
    (hr2 : ∑' x, compPmf comp x ^ 2 / q x ≤ r) :
    ∀ K : Nat,
      Summable (fun xs : Fin K → α => compPmf (drawIID comp K) xs ^ 2 / ∏ i : Fin K, q (xs i)) ∧
      (∑' xs : Fin K → α, compPmf (drawIID comp K) xs ^ 2 / ∏ i : Fin K, q (xs i)) ≤ r ^ K := by
  classical
  intro K
  induction K with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, div_one, pow_zero, tsum_fintype]
    have h1 : ∀ xs : Fin 0 → α, compPmf (drawIID comp 0) xs = 1 := fun xs => by
      unfold compPmf drawIID
      have : (pure (Fin.elim0 : Fin 0 → α) : ProbComp (Fin 0 → α)) = pure xs := by
        congr 1; funext i; exact Fin.elim0 i
      rw [this, prEvent_pure]; simp
    simp [h1]
  | succ K ih =>
    let e : (Fin (K + 1) → α) ≃ α × (Fin K → α) :=
      { toFun := fun xs => (xs 0, fun i => xs i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun xs => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    have hpmf : ∀ xs : Fin (K + 1) → α,
        compPmf (drawIID comp (K + 1)) xs =
          compPmf comp (xs 0) * compPmf (drawIID comp K) (fun i => xs i.succ) := fun xs => by
      unfold compPmf
      conv_lhs => unfold drawIID
      rw [OracleComp.prEvent_bind_eq_tsum]
      have hterm : ∀ x : α,
          Pr{let y ← comp}[y = x] * Pr{let r ← (do let ys ← drawIID comp K; pure (Fin.cons x ys))}[r = xs] =
          if x = xs 0 then Pr{let y ← comp}[y = xs 0] * Pr{let ys ← drawIID comp K}[ys = fun i => xs i.succ] else 0 := by
        intro x
        by_cases hx : x = xs 0
        · subst hx; rw [if_pos rfl]; congr 1
          rw [OracleComp.prEvent_bind_eq_tsum]
          have ht2 : ∀ ys : Fin K → α,
              Pr{let y ← drawIID comp K}[y = ys] * Pr{let r ← (pure (Fin.cons (xs 0) ys) : ProbComp (Fin (K + 1) → α))}[r = xs] =
              if ys = fun i => xs i.succ then Pr{let y ← drawIID comp K}[y = fun i => xs i.succ] else 0 := fun ys => by
            by_cases hys : ys = fun i => xs i.succ
            · subst hys
              have hcons : Fin.cons (xs 0) (fun i => xs i.succ) = xs := by
                funext i; refine Fin.cases rfl (fun _ => rfl) i
              rw [if_pos rfl, hcons, prEvent_pure]; simp
            · have hne : Fin.cons (xs 0) ys ≠ xs := fun heq => hys (funext fun i => by
                have := congrFun heq i.succ; simpa using this)
              rw [if_neg hys, prEvent_pure]; simp [hne]
          simp_rw [ht2, tsum_ite_eq]
        · rw [if_neg hx]
          have h0 : Pr{let r ← (do let ys ← drawIID comp K; pure (Fin.cons x ys))}[r = xs] = 0 := by
            rw [OracleComp.prEvent_bind_eq_tsum]
            have ht2 : ∀ ys : Fin K → α,
                Pr{let y ← drawIID comp K}[y = ys] * Pr{let r ← (pure (Fin.cons x ys) : ProbComp (Fin (K + 1) → α))}[r = xs] = 0 := fun ys => by
              have hne : Fin.cons x ys ≠ xs := fun heq => hx (by have := congrFun heq 0; simpa using this)
              rw [prEvent_pure]; simp [hne]
            simp_rw [ht2, tsum_zero]
          rw [h0, mul_zero]
      simp_rw [hterm, tsum_ite_eq]; exact ENNReal.toReal_mul
    have hfac : (fun xs : Fin (K + 1) → α => compPmf (drawIID comp (K + 1)) xs ^ 2 / ∏ i : Fin (K + 1), q (xs i)) =
        (fun p : α × (Fin K → α) =>
          (compPmf comp p.1 ^ 2 / q p.1) *
            (compPmf (drawIID comp K) p.2 ^ 2 / ∏ i : Fin K, q (p.2 i))) ∘ e := by
      funext xs
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hpmf, Fin.prod_univ_succ]
      ring
    have hprod_sum : Summable (fun p : α × (Fin K → α) =>
        (compPmf comp p.1 ^ 2 / q p.1) *
          (compPmf (drawIID comp K) p.2 ^ 2 / ∏ i : Fin K, q (p.2 i))) := by
      have hf0 : ∀ x : α, 0 ≤ compPmf comp x ^ 2 / q x := fun x => div_nonneg (sq_nonneg _) (hq_pos x).le
      have hg0 : ∀ ys : Fin K → α, 0 ≤ compPmf (drawIID comp K) ys ^ 2 / ∏ i : Fin K, q (ys i) :=
        fun ys => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (hq_pos (ys i)).le)
      exact @summable_prod_mul α (Fin K → α)
        (fun x => compPmf comp x ^ 2 / q x)
        (fun ys => compPmf (drawIID comp K) ys ^ 2 / ∏ i : Fin K, q (ys i))
        hsum ih.1 hf0 hg0
    have hts : (∑' xs : Fin (K + 1) → α, compPmf (drawIID comp (K + 1)) xs ^ 2 / ∏ i : Fin (K + 1), q (xs i)) =
        ∑' p : α × (Fin K → α), (compPmf comp p.1 ^ 2 / q p.1) *
          (compPmf (drawIID comp K) p.2 ^ 2 / ∏ i : Fin K, q (p.2 i)) := by
      rw [← e.tsum_eq]
      exact tsum_congr fun xs => by
        dsimp only [e, Equiv.coe_fn_mk]; rw [hpmf, Fin.prod_univ_succ]; ring
    refine ⟨by rw [hfac]; exact (e.summable_iff).mpr hprod_sum, ?_⟩
    rw [hts, ← hsum.tsum_mul_tsum ih.1 hprod_sum, pow_succ']
    exact mul_le_mul hr2 ih.2
      (tsum_nonneg fun ys => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (hq_pos (ys i)).le))
      hr

/-- **Single-Ladder AS18 Hit Probability via Rényi-2**:
If `R_2(rv64KleinSample ‖ D_{Λ, s0}) ≤ r` (`r ≥ 0`), then after `K` samples in `oracleLadder`:
`Pr[stf.bestNorm ≤ B] ≥ 1 - √(r^K * exp(-p_hit * levelPairsLB m K t))`! -/
theorem oracleLadder_hit_prob_ge_renyi2 (D : Nat → Int) (MU : Nat → Nat → Int)
    (pi pos m : Nat) (hm : m ≤ AS18_BETA)
    (R : Matrix (Fin m) (Fin m) ℝ) (hdet : R.det ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (v : Fin m → Int) (hv_ne : v ≠ 0)
    (t : Nat) (ht : t < AS18_T) (K : Nat)
    {p_hit r : ℝ} (hp0 : 0 ≤ p_hit) (hp1 : p_hit ≤ 1) (hr0 : 0 ≤ r)
    (hhit : ∀ c : Fin m → Bool,
      p_hit ≤ ∑' y : { y : Fin m → Int // inCoset c y },
        (gaussRhoR R (s0 / (Real.sqrt 2) ^ t) y.1 / cosetMassR R (s0 / (Real.sqrt 2) ^ t) c) *
        ((gaussRhoR R (s0 / (Real.sqrt 2) ^ t) (y.1 + (2 : Int) • v) +
          gaussRhoR R (s0 / (Real.sqrt 2) ^ t) (y.1 - (2 : Int) • v)) /
         cosetMassR R (s0 / (Real.sqrt 2) ^ t) c))
    (hsum_r2 : Summable (fun x : Fin m → Int =>
        compPmf (rv64KleinSample D MU pi pos m) x ^ 2 /
          (gaussRhoR R s0 x / (∑' y : Fin m → Int, gaussRhoR R s0 y))))
    (hr2 : ∑' x : Fin m → Int,
        compPmf (rv64KleinSample D MU pi pos m) x ^ 2 /
          (gaussRhoR R s0 x / (∑' y : Fin m → Int, gaussRhoR R s0 y)) ≤ r)
    (st0 : OracleState m) (hempty : ∀ lv idx, st0.table lv idx = none)
    (B : Int) (hv_norm : as18ProjNorm MU D pos m v ≤ B)
    (hv_neg_norm : as18ProjNorm MU D pos m (-v) ≤ B) :
    ENNReal.ofReal (1 - Real.sqrt (r ^ K * Real.exp (-p_hit * (levelPairsLB m K t : ℝ)))) ≤
      Pr{let stf ← oracleLadder D MU pi pos m hm K st0}[stf.bestNorm ≤ B] := by
  classical
  let Z_L := ∑' y : Fin m → Int, gaussRhoR R s0 y
  have hsum_g := summable_gaussRhoR hdet hs0
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRhoR_pos R s0 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRhoR_pos _ _ _).le)
  let q : (Fin m → Int) → ℝ := fun x => gaussRhoR R s0 x / Z_L
  have hq_pos : ∀ x, 0 < q x := fun x => div_pos (gaussRhoR_pos _ _ _) hZL_pos
  have hq_sum : Summable q := hsum_g.div_const Z_L
  have hq_one : ∑' x, q x = 1 := by
    dsimp only [q]; rw [tsum_div_const, div_self hZL_pos.ne']
  let qK : (Fin K → (Fin m → Int)) → ℝ := fun xs => ∏ i : Fin K, q (xs i)
  have hqK_pos : ∀ xs, 0 < qK xs := fun xs => Finset.prod_pos fun _ _ => hq_pos _
  have hqK_sum_all : ∀ n : Nat, Summable (fun xs : Fin n → (Fin m → Int) => ∏ i : Fin n, q (xs i)) := by
    intro n
    induction n with
    | zero => exact Summable.of_finite
    | succ n ih =>
      let e : (Fin (n + 1) → (Fin m → Int)) ≃ (Fin m → Int) × (Fin n → (Fin m → Int)) :=
        { toFun := fun xs => (xs 0, fun i => xs i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun xs => by funext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      have hrew : (fun xs : Fin (n + 1) → (Fin m → Int) => ∏ i : Fin (n + 1), q (xs i)) =
          (fun p : (Fin m → Int) × (Fin n → (Fin m → Int)) => q p.1 * ∏ i : Fin n, q (p.2 i)) ∘ e := by
        funext xs; simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl
      rw [hrew]
      have hg0 : ∀ ys : Fin n → (Fin m → Int), 0 ≤ ∏ i : Fin n, q (ys i) :=
        fun ys => Finset.prod_nonneg fun i _ => (hq_pos (ys i)).le
      exact (e.summable_iff).mpr (@summable_prod_mul (Fin m → Int) (Fin n → (Fin m → Int))
        q (fun ys => ∏ i : Fin n, q (ys i)) hq_sum ih (fun x => (hq_pos x).le) hg0)
  have hqK_sum : Summable qK := hqK_sum_all K
  have hqK_one : ∑' xs : Fin K → (Fin m → Int), qK xs = 1 := by
    have hprod : ∀ n : Nat, ∑' xs : Fin n → (Fin m → Int), ∏ i : Fin n, q (xs i) = 1 := by
      intro n
      induction n with
      | zero => simp [tsum_fintype]
      | succ n ih =>
        let e : (Fin (n + 1) → (Fin m → Int)) ≃ (Fin m → Int) × (Fin n → (Fin m → Int)) :=
          { toFun := fun xs => (xs 0, fun i => xs i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun xs => by funext i; refine Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨_, _⟩ => rfl }
        have hsn := hqK_sum_all n
        have hts : (∑' xs : Fin (n + 1) → (Fin m → Int), ∏ i : Fin (n + 1), q (xs i)) =
            ∑' p : (Fin m → Int) × (Fin n → (Fin m → Int)), q p.1 * ∏ i : Fin n, q (p.2 i) := by
          rw [← e.tsum_eq]; exact tsum_congr fun xs => by rw [Fin.prod_univ_succ]; rfl
        have hsn_nn : ∀ ys : Fin n → (Fin m → Int), 0 ≤ ∏ i : Fin n, q (ys i) :=
          fun ys => Finset.prod_nonneg fun i _ => (hq_pos (ys i)).le
        have hpm := @summable_prod_mul (Fin m → Int) (Fin n → (Fin m → Int))
          q (fun ys => ∏ i : Fin n, q (ys i)) hq_sum hsn (fun x => (hq_pos x).le) hsn_nn
        rw [hts, ← hq_sum.tsum_mul_tsum hsn hpm, hq_one, ih, one_mul]
    exact hprod K
  have hr2K := renyi2_drawIID_le (rv64KleinSample D MU pi pos m) q hq_pos hr0 hsum_r2 hr2 K
  let Hit : (Fin K → (Fin m → Int)) → Prop := fun xs =>
    ∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v
  let Miss : (Fin K → (Fin m → Int)) → Prop := fun xs => ¬ Hit xs
  have hideal := iid_iterLevelStream_hit_prob_ge (K := K) (t := t) hdet hs0 v hv_ne hp0 hp1 hhit
  have hmiss_q : (∑' xs, if Miss xs then qK xs else 0) ≤ Real.exp (-p_hit * (levelPairsLB m K t : ℝ)) := by
    have hsum_hit : Summable (fun xs => if Hit xs then qK xs else 0) :=
      hqK_sum.of_nonneg_of_le (fun xs => by split_ifs <;> [exact (hqK_pos xs).le; exact le_rfl])
        (fun xs => by split_ifs <;> [exact le_rfl; exact (hqK_pos xs).le])
    have hsum_miss : Summable (fun xs => if Miss xs then qK xs else 0) :=
      hqK_sum.of_nonneg_of_le (fun xs => by split_ifs <;> [exact (hqK_pos xs).le; exact le_rfl])
        (fun xs => by split_ifs <;> [exact le_rfl; exact (hqK_pos xs).le])
    have hadd : (∑' xs, if Hit xs then qK xs else 0) + (∑' xs, if Miss xs then qK xs else 0) = 1 := by
      rw [← hsum_hit.tsum_add hsum_miss]
      refine (tsum_congr fun xs => ?_).trans hqK_one
      by_cases h : Hit xs <;> simp [Miss, h]
    linarith
  have hmiss_P : (Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Miss xs]).toReal ≤
      Real.sqrt (r ^ K * Real.exp (-p_hit * (levelPairsLB m K t : ℝ))) := by
    have h1 := renyi2_event_transfer (drawIID (rv64KleinSample D MU pi pos m) K) qK hqK_pos hqK_sum
      (pow_nonneg hr0 K) hr2K.1 hr2K.2 Miss
    exact h1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmiss_q (pow_nonneg hr0 K)))
  have hhit_P : ENNReal.ofReal (1 - Real.sqrt (r ^ K * Real.exp (-p_hit * (levelPairsLB m K t : ℝ)))) ≤
      Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Hit xs] := by
    have hadd : Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Hit xs] +
        Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Miss xs] = 1 := by
      rw [OracleComp.prEvent_eq_tsum_ite, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_add]
      refine (tsum_congr fun xs => ?_).trans (OracleComp.tsum_prEvent_eq_one (drawIID (rv64KleinSample D MU pi pos m) K))
      by_cases h : Hit xs <;> simp [Miss, h]
    have haddR : (Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Hit xs]).toReal +
        (Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Miss xs]).toReal = 1 := by
      rw [← ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _), hadd, ENNReal.toReal_one]
    calc ENNReal.ofReal (1 - Real.sqrt (r ^ K * Real.exp (-p_hit * (levelPairsLB m K t : ℝ))))
        ≤ ENNReal.ofReal (Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Hit xs]).toReal :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Hit xs] :=
          ENNReal.ofReal_toReal (prEvent_ne_top _)
  have hmono : Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[Hit xs] ≤
      Pr{let stf ← oracleLadder D MU pi pos m hm K st0}[stf.bestNorm ≤ B] := by
    rw [oracleLadder_eq_drawIID_bind, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
    refine ENNReal.tsum_le_tsum fun xs => ?_
    by_cases hE : Hit xs
    · rw [if_pos hE]
      obtain ⟨d, hd, hdv⟩ := hE
      have hd_ne : ∃ u : Fin m, d u ≠ 0 := by
        have hv_ex : ∃ u : Fin m, v u ≠ 0 := by
          by_contra hall; push Not at hall; exact hv_ne (funext hall)
        obtain ⟨u, hu⟩ := hv_ex
        rcases hdv with rfl | rfl
        · exact ⟨u, hu⟩
        · exact ⟨u, by simp [hu]⟩
      have hbn : ((List.ofFn xs).foldl (oraclePush D MU pos m hm AS18_T) st0).bestNorm ≤ B := by
        have h1 := (oraclePush_fold_equiv_iterLevelStream D MU pos m hm st0 hempty (List.ofFn xs)).2
          ⟨t, ht⟩ d hd hd_ne
        rcases hdv with rfl | rfl
        · exact le_trans h1 hv_norm
        · exact le_trans h1 hv_neg_norm
      simp [hbn]
    · rw [if_neg hE]; exact bot_le
  exact le_trans hhit_P hmono

-- =====================================================================
-- 2. Rényi-2 Bound for 1D Rejection Sampler (`rv64Sample1D`)
-- =====================================================================

/-- Exact closed form of `compPmf (rv64Sample1D B R c0 half thresh) z` in `ℝ`. -/
private theorem rv64Sample1D_compPmf_eq_gen {M : Nat} (hM : M = 192) {B R : Nat} {c0 half : ℤ} (thresh : Nat → Nat)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192)
    (hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M))
    (z : ℤ) :
    let w : ℤ → ℝ := fun z =>
      if h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
        (thresh (z - (c0 - half)).toNat : ℝ) / (2 : ℝ) ^ M
      else 0
    let W : ℝ := ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ M
    let q : ℝ := 1 - ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)
    compPmf (rv64Sample1D B R c0 half thresh) z =
      (if c0 = z then q ^ R else 0) + (w z / W) * (1 - q ^ R) := by
  intro w W q
  have h2B_pos : (0 : ℝ) < (2 ^ B : ℝ) := pow_pos (by norm_num) B
  have h2_192_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hP_le1 : ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M) ≤ 1 := by
    calc ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)
        ≤ ∑ _k ∈ Finset.range (2 ^ B), (2 : ℝ) ^ M / ((2 ^ B : ℝ) * (2 : ℝ) ^ M) :=
          Finset.sum_le_sum fun k hk =>
            div_le_div_of_nonneg_right
              ((Nat.cast_le.mpr ((hM ▸ ht k (Finset.mem_range.mp hk)))).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat]))
              (mul_pos h2B_pos h2_192_pos).le
      _ = (2 ^ B : ℝ) * ((2 : ℝ) ^ M / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = 1 := by rw [← mul_div_assoc, div_self (mul_pos h2B_pos h2_192_pos).ne']
  have hW_eq : W = (2 ^ B : ℝ) * (1 - q) := by
    dsimp only [W, q]
    have : 1 - (1 - ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)) =
        ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M) := by ring
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by field_simp [h2B_pos.ne', h2_192_pos.ne']
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith
  have hgeom : ∑ r ∈ Finset.range R, q ^ r = (1 - q ^ R) / (1 - q) := by
    have h1 := geom_sum_mul q R
    have hne : q - 1 ≠ 0 := by linarith
    have h2 : ∑ r ∈ Finset.range R, q ^ r = (q ^ R - 1) / (q - 1) := eq_div_of_mul_eq hne h1
    rw [h2]; field_simp [hne, (show 1 - q ≠ 0 by linarith)]; ring
  unfold compPmf
  rw [rv64Sample1D_prob_eq, ENNReal.toReal_add (by split_ifs <;> [exact prEvent_ne_top _; exact ENNReal.zero_ne_top])
    (by
      have hle : (∑' k : Nat, if c0 + (k : ℤ) - half = z then Pr{let r ← rv64Loop1D B thresh R none}[r = some k] else 0) ≤
          Pr{let x ← rv64Sample1D B R c0 half thresh}[x = z] := by
        rw [rv64Sample1D_prob_eq]; exact le_add_self
      exact ne_top_of_le_ne_top (prEvent_ne_top _) hle)]
  congr 1
  · split_ifs with hc
    · rw [rv64Loop1D_prob_none_of_none, ENNReal.toReal_pow, rv64Trial1D_prob_none_toReal thresh hB ht, ← hM]
    · simp
  · have htsum_eq : (∑' k : Nat, if c0 + (k : ℤ) - half = z then Pr{let r ← rv64Loop1D B thresh R none}[r = some k] else 0) =
        if h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
          Pr{let r ← rv64Loop1D B thresh R none}[r = some (z - (c0 - half)).toNat]
        else 0 := by
      by_cases h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ)
      · rw [dif_pos h, tsum_eq_single (z - (c0 - half)).toNat]
        · rw [if_pos (by omega)]
        · intro k hk; rw [if_neg (by omega)]
      · rw [dif_neg h]
        refine (tsum_congr fun k => ?_).trans tsum_zero
        by_cases hkz : c0 + (k : ℤ) - half = z
        · rw [if_pos hkz]
          have hge : 2 ^ B ≤ k := by omega
          rw [rv64Loop1D_prob_some_of_none, rv64Trial1D_prob_some_of_ge thresh hge, zero_mul]
        · rw [if_neg hkz]
    rw [htsum_eq]
    by_cases h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ)
    · rw [dif_pos h]
      set k := (z - (c0 - half)).toNat
      have hk : k < 2 ^ B := by omega
      rw [rv64Loop1D_prob_some_of_none, rv64Trial1D_prob_some thresh hB hk (ht k hk),
          ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow]
      simp only [ENNReal.toReal_ofNat]
      have hsum_toR : (∑ r ∈ Finset.range R, (Pr{let r ← rv64Trial1D B thresh}[r = none]) ^ r).toReal =
          ∑ r ∈ Finset.range R, q ^ r := by
        rw [ENNReal.toReal_sum (fun r _ => ENNReal.pow_ne_top (prEvent_ne_top _))]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ENNReal.toReal_pow, rv64Trial1D_prob_none_toReal thresh hB ht, ← hM]
      rw [hsum_toR, hgeom]
      have hwz : w z = (thresh k : ℝ) / (2 : ℝ) ^ M := by dsimp only [w]; rw [dif_pos h]
      rw [hwz, hW_eq]
      have h1q : 0 < 1 - q := by dsimp only [q]; linarith
      rw [← hM]; field_simp [h1q.ne', h2B_pos.ne', h2_192_pos.ne']
    · rw [dif_neg h, ENNReal.toReal_zero]
      have hwz : w z = 0 := by dsimp only [w]; rw [dif_neg h]
      rw [hwz, zero_div, zero_mul]

/-- **1D Rejection Sampler Rényi-2 Divergence Bound**:
For any `rv64Sample1D B R c0 half thresh` (`B ≤ 64`) vs target `g z / Z` (`g > 0`, `∑' z, g z = Z`):
If on the active support (`w z > 0`, which is finite of size `≤ 2^B`) we have:
- `|w z - g z| ≤ δ_rel * g z + δ_add`,
- `g_min ≤ g z`,
- `|W - Z| ≤ δ_W * Z` (`δ_W ≤ 1 / 2`),
- outside the active support, `∑'_{w z = 0} g z ≤ δ_tail`,
then `Summable (fun z => compPmf ... z ^ 2 / (g z / Z))` and:
`∑' z, compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z) ≤
  1 + δ_tail / Z + 8 * (δ_rel + δ_W) ^ 2 + 8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) + q ^ R * (Z / g c0)`! -/
private theorem renyi2_sample1d_le_gen {M : Nat} (hM : M = 192) {B R : Nat} {c0 half : ℤ} (thresh : Nat → Nat)
    (g : ℤ → ℝ) (hg_pos : ∀ z, 0 < g z) (hg_sum : Summable g)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192)
    (hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M))
    {δ_rel δ_add δ_W δ_tail g_min : ℝ}
    (hδr : 0 ≤ δ_rel) (hδa : 0 ≤ δ_add) (hδW0 : 0 ≤ δ_W) (hδW1 : δ_W ≤ 1 / 2)
    (hg_min_pos : 0 < g_min)
    (hsupp : ∀ k < 2 ^ B, 0 < thresh k →
      let z := c0 + (k : ℤ) - half
      |(thresh k : ℝ) / (2 : ℝ) ^ M - g z| ≤ δ_rel * g z + δ_add ∧ g_min ≤ g z)
    (hW_err : |(∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ M) - (∑' z, g z)| ≤
      δ_W * (∑' z, g z))
    (htail : (∑' z : ℤ, if (∃ k : Nat, k < 2 ^ B ∧ c0 + (k : ℤ) - half = z ∧ 0 < thresh k) then (0 : ℝ) else g z) ≤
      δ_tail) :
    let Z := ∑' z, g z
    let q := 1 - ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)
    Summable (fun z : ℤ => compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z)) ∧
    (∑' z : ℤ, compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z)) ≤
      1 + δ_tail / Z + 8 * (δ_rel + δ_W) ^ 2 +
        8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) + q ^ R * (Z / g c0) := by
  classical
  intro Z q
  have hZ_pos : 0 < Z := lt_of_lt_of_le (hg_pos 0) (hg_sum.le_tsum 0 fun _ _ => (hg_pos _).le)
  let w : ℤ → ℝ := fun z =>
    if h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
      (thresh (z - (c0 - half)).toNat : ℝ) / (2 : ℝ) ^ M
    else 0
  let W : ℝ := ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ M
  have hW_pos : 0 < W := by
    have h2B : (0 : ℝ) < (2 ^ B : ℝ) := pow_pos (by norm_num) B
    have hmul : W = (2 ^ B : ℝ) * ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M) := by
      dsimp only [W]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by field_simp [h2B.ne']
    rw [hmul]; exact mul_pos h2B hP_pos
  have hW_ge : Z / 2 ≤ W := by
    have h1 : -(δ_W * Z) ≤ W - Z := (abs_le.mp hW_err).1
    nlinarith
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h2B : (0 : ℝ) < (2 ^ B : ℝ) := pow_pos (by norm_num) B
    have h2_192 : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hle : ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M) ≤ 1 := by
      calc ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)
          ≤ ∑ _k ∈ Finset.range (2 ^ B), (2 : ℝ) ^ M / ((2 ^ B : ℝ) * (2 : ℝ) ^ M) :=
            Finset.sum_le_sum fun k hk =>
              div_le_div_of_nonneg_right
                ((Nat.cast_le.mpr ((hM ▸ ht k (Finset.mem_range.mp hk)))).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat]))
                (mul_pos h2B h2_192).le
        _ = (2 ^ B : ℝ) * ((2 : ℝ) ^ M / ((2 ^ B : ℝ) * (2 : ℝ) ^ M)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = 1 := by rw [← mul_div_assoc, div_self (mul_pos h2B h2_192).ne']
    linarith
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith
  have hqR_nn : 0 ≤ q ^ R := pow_nonneg hq_nn R
  have hqR_le1 : q ^ R ≤ 1 := pow_le_one₀ hq_nn hq_le1
  let winS : Finset ℤ := (Finset.range (2 ^ B)).image (fun k : Nat => c0 + (k : ℤ) - half)
  have hw_zero_outside : ∀ z ∉ winS, w z = 0 := fun z hz => by
    dsimp only [w]
    rw [dif_neg]
    intro h
    apply hz
    rw [Finset.mem_image]
    refine ⟨(z - (c0 - half)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hP_zero_outside : ∀ z ∉ insert c0 winS, compPmf (rv64Sample1D B R c0 half thresh) z = 0 := fun z hz => by
    rw [rv64Sample1D_compPmf_eq_gen hM thresh hB ht hP_pos z]
    have hne : c0 ≠ z := fun h => hz (Finset.mem_insert.mpr (Or.inl h.symm))
    have hnw : z ∉ winS := fun h => hz (Finset.mem_insert.mpr (Or.inr h))
    dsimp only [w] at hw_zero_outside; dsimp only; rw [if_neg hne, hw_zero_outside z hnw]; ring
  have hsum_r2 : Summable (fun z : ℤ => compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z)) :=
    summable_of_ne_finset_zero (s := insert c0 winS) fun z hz => by
      rw [hP_zero_outside z hz]; simp
  refine ⟨hsum_r2, ?_⟩
  -- Convexity step: P(z)^2 ≤ (1 - q^R) * (w z / W)^2 + q^R * (if c0 = z then 1 else 0)
  have hconv : ∀ z : ℤ,
      compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z) ≤
        (w z / W) ^ 2 / (g z / Z) + (if c0 = z then q ^ R * (Z / g c0) else 0) := fun z => by
    rw [rv64Sample1D_compPmf_eq_gen hM thresh hB ht hP_pos z]
    have hQpos : 0 < g z / Z := div_pos (hg_pos z) hZ_pos
    set a := w z / W
    set b : ℝ := if c0 = z then 1 else 0
    have hlin : (if c0 = z then q ^ R else 0) + a * (1 - q ^ R) = (1 - q ^ R) * a + q ^ R * b := by
      dsimp only [b]; split_ifs <;> ring
    rw [hlin]
    have hsq_conv : ((1 - q ^ R) * a + q ^ R * b) ^ 2 ≤ (1 - q ^ R) * a ^ 2 + q ^ R * b ^ 2 := by
      have hdiff : ((1 - q ^ R) * a ^ 2 + q ^ R * b ^ 2) - ((1 - q ^ R) * a + q ^ R * b) ^ 2 =
          (1 - q ^ R) * q ^ R * (a - b) ^ 2 := by ring
      have hnn : 0 ≤ (1 - q ^ R) * q ^ R * (a - b) ^ 2 := by positivity
      linarith
    have hdiv := div_le_div_of_nonneg_right hsq_conv hQpos.le
    rw [add_div] at hdiv
    have h1 : (1 - q ^ R) * a ^ 2 / (g z / Z) ≤ a ^ 2 / (g z / Z) := by
      apply div_le_div_of_nonneg_right _ hQpos.le
      nlinarith [sq_nonneg a]
    have h2 : q ^ R * b ^ 2 / (g z / Z) = if c0 = z then q ^ R * (Z / g c0) else 0 := by
      dsimp only [b]; split_ifs with hc
      · subst hc; field_simp [(hg_pos c0).ne', hZ_pos.ne']
      · simp
    linarith
  have hsum_P0 : Summable (fun z : ℤ => (w z / W) ^ 2 / (g z / Z)) :=
    summable_of_ne_finset_zero (s := winS) fun z hz => by rw [hw_zero_outside z hz]; simp
  have hsum_c0 : Summable (fun z : ℤ => if c0 = z then q ^ R * (Z / g c0) else 0) :=
    summable_of_ne_finset_zero (s := {c0}) fun z hz => by
      simp only [Finset.mem_singleton] at hz; rw [if_neg (Ne.symm hz)]
  have hstep1 : (∑' z : ℤ, compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z)) ≤
      (∑' z : ℤ, (w z / W) ^ 2 / (g z / Z)) + q ^ R * (Z / g c0) := by
    calc (∑' z : ℤ, compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z))
        ≤ ∑' z : ℤ, ((w z / W) ^ 2 / (g z / Z) + (if c0 = z then q ^ R * (Z / g c0) else 0)) :=
          Summable.tsum_le_tsum hconv hsum_r2 (hsum_P0.add hsum_c0)
      _ = (∑' z : ℤ, (w z / W) ^ 2 / (g z / Z)) +
            ∑' z : ℤ, if c0 = z then q ^ R * (Z / g c0) else 0 :=
          Summable.tsum_add hsum_P0 hsum_c0
      _ = (∑' z : ℤ, (w z / W) ^ 2 / (g z / Z)) + q ^ R * (Z / g c0) := by
          rw [tsum_eq_single c0 (fun z hz => if_neg (Ne.symm hz)), if_pos rfl]
  -- Now bound `∑' z, (w z / W)^2 / (g z / Z) = 1 + ∑' z, (w z / W - g z / Z)^2 / (g z / Z)`
  have hw_sum : Summable (fun z : ℤ => w z / W) :=
    summable_of_ne_finset_zero (s := winS) fun z hz => by rw [hw_zero_outside z hz]; simp
  have hw_sum_one : ∑' z : ℤ, w z / W = 1 := by
    rw [tsum_div_const, tsum_eq_sum (s := winS) (fun z hz => hw_zero_outside z hz)]
    have hsumW : ∑ z ∈ winS, w z = W := by
      dsimp only [winS, W]
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < 2 ^ B := Finset.mem_range.mp hk
      dsimp only [w]
      rw [dif_pos (by omega)]
      have hto : (c0 + (k : ℤ) - half - (c0 - half)).toNat = k := by omega
      rw [hto]
    rw [hsumW, div_self hW_pos.ne']
  have hQ_sum : Summable (fun z : ℤ => g z / Z) := hg_sum.div_const Z
  have hQ_sum_one : ∑' z : ℤ, g z / Z = 1 := by
    rw [tsum_div_const, div_self hZ_pos.ne']
  have hchi2_id : (∑' z : ℤ, (w z / W) ^ 2 / (g z / Z)) =
      1 + ∑' z : ℤ, (w z / W - g z / Z) ^ 2 / (g z / Z) := by
    have hpt : ∀ z : ℤ, (w z / W - g z / Z) ^ 2 / (g z / Z) =
        (w z / W) ^ 2 / (g z / Z) - 2 * (w z / W) + g z / Z := fun z => by
      have hgz := (hg_pos z).ne'
      have hZn := hZ_pos.ne'
      field_simp [hgz, hZn]; ring
    simp_rw [hpt]
    rw [Summable.tsum_add (hsum_P0.sub (hw_sum.mul_left 2)) hQ_sum,
        Summable.tsum_sub hsum_P0 (hw_sum.mul_left 2),
        tsum_mul_left, hw_sum_one, hQ_sum_one]
    ring
  -- Pointwise bound on `(w z / W - g z / Z)^2 / (g z / Z)`
  let active : ℤ → Prop := fun z => ∃ k : Nat, k < 2 ^ B ∧ c0 + (k : ℤ) - half = z ∧ 0 < thresh k
  have hchi2_pt : ∀ z : ℤ,
      (w z / W - g z / Z) ^ 2 / (g z / Z) ≤
        (if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) + 8 * δ_add ^ 2 / (Z * g_min)
         else g z / Z) := fun z => by
    by_cases ha : active z
    · rw [if_pos ha]
      obtain ⟨k, hk_lt, hkz, hk_pos⟩ := ha
      have hwz : w z = (thresh k : ℝ) / (2 : ℝ) ^ M := by
        dsimp only [w]; rw [dif_pos (by omega)]
        have : (z - (c0 - half)).toNat = k := by omega
        rw [this]
      have hsk := hsupp k hk_lt hk_pos
      dsimp only at hsk
      rw [hkz] at hsk
      have habs : |w z / W - g z / Z| ≤ 2 * (δ_rel + δ_W) * (g z / Z) + 2 * δ_add / Z := by
        have hdiff : w z / W - g z / Z = (w z - g z) / W + (g z / Z) * ((Z - W) / W) := by
          field_simp [hW_pos.ne', hZ_pos.ne']; ring
        rw [hdiff]
        have h1 : |(w z - g z) / W| ≤ 2 * δ_rel * (g z / Z) + 2 * δ_add / Z := by
          rw [abs_div, abs_of_pos hW_pos, hwz]
          have hgz := hg_pos z
          calc |(thresh k : ℝ) / (2 : ℝ) ^ M - g z| / W
              ≤ (δ_rel * g z + δ_add) / W := div_le_div_of_nonneg_right hsk.1 hW_pos.le
            _ ≤ (δ_rel * g z + δ_add) / (Z / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hW_ge
            _ = 2 * δ_rel * (g z / Z) + 2 * δ_add / Z := by field_simp [hZ_pos.ne']
        have h2 : |(g z / Z) * ((Z - W) / W)| ≤ 2 * δ_W * (g z / Z) := by
          rw [abs_mul, abs_of_pos (div_pos (hg_pos z) hZ_pos), abs_div, abs_of_pos hW_pos, abs_sub_comm]
          have hZW : |W - Z| / W ≤ 2 * δ_W := by
            calc |W - Z| / W ≤ (δ_W * Z) / W := div_le_div_of_nonneg_right hW_err hW_pos.le
              _ ≤ (δ_W * Z) / (Z / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hW_ge
              _ = 2 * δ_W := by field_simp [hZ_pos.ne']
          calc (g z / Z) * (|W - Z| / W) ≤ (g z / Z) * (2 * δ_W) :=
                mul_le_mul_of_nonneg_left hZW (div_nonneg (hg_pos z).le hZ_pos.le)
            _ = 2 * δ_W * (g z / Z) := by ring
        calc |(w z - g z) / W + (g z / Z) * ((Z - W) / W)|
            ≤ |(w z - g z) / W| + |(g z / Z) * ((Z - W) / W)| := abs_add_le _ _
          _ ≤ (2 * δ_rel * (g z / Z) + 2 * δ_add / Z) + 2 * δ_W * (g z / Z) := add_le_add h1 h2
          _ = 2 * (δ_rel + δ_W) * (g z / Z) + 2 * δ_add / Z := by ring
      have hsq : (w z / W - g z / Z) ^ 2 ≤
          2 * (2 * (δ_rel + δ_W) * (g z / Z)) ^ 2 + 2 * (2 * δ_add / Z) ^ 2 := by
        have h1 : (w z / W - g z / Z) ^ 2 ≤ (2 * (δ_rel + δ_W) * (g z / Z) + 2 * δ_add / Z) ^ 2 := by
          rw [← sq_abs (w z / W - g z / Z)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have h2 : (2 * (δ_rel + δ_W) * (g z / Z) + 2 * δ_add / Z) ^ 2 ≤
            2 * (2 * (δ_rel + δ_W) * (g z / Z)) ^ 2 + 2 * (2 * δ_add / Z) ^ 2 := by
          nlinarith [sq_nonneg (2 * (δ_rel + δ_W) * (g z / Z) - 2 * δ_add / Z)]
        exact h1.trans h2
      have hQpos : 0 < g z / Z := div_pos (hg_pos z) hZ_pos
      calc (w z / W - g z / Z) ^ 2 / (g z / Z)
          ≤ (2 * (2 * (δ_rel + δ_W) * (g z / Z)) ^ 2 + 2 * (2 * δ_add / Z) ^ 2) / (g z / Z) :=
            div_le_div_of_nonneg_right hsq hQpos.le
        _ = 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) + 8 * δ_add ^ 2 / (Z * g z) := by
            field_simp [hZ_pos.ne', (hg_pos z).ne']; ring
        _ ≤ 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) + 8 * δ_add ^ 2 / (Z * g_min) :=
            add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (mul_pos hZ_pos hg_min_pos)
              (mul_le_mul_of_nonneg_left hsk.2 hZ_pos.le))
    · rw [if_neg ha]
      have hw0 : w z = 0 := by
        dsimp only [w]
        split_ifs with h
        · have hk_lt : (z - (c0 - half)).toNat < 2 ^ B := by omega
          have hk0 : thresh (z - (c0 - half)).toNat = 0 := by
            by_contra hne
            exact ha ⟨(z - (c0 - half)).toNat, hk_lt, by omega, Nat.pos_of_ne_zero hne⟩
          simp only [hk0, Nat.cast_zero, zero_div]
        · rfl
      rw [hw0, zero_div, zero_sub, neg_sq, sq, mul_div_cancel_right₀ _ (div_pos (hg_pos z) hZ_pos).ne']
  have hsum_chi2 : Summable (fun z : ℤ => (w z / W - g z / Z) ^ 2 / (g z / Z)) := by
    have hpt : ∀ z : ℤ, (w z / W - g z / Z) ^ 2 / (g z / Z) =
        (w z / W) ^ 2 / (g z / Z) - 2 * (w z / W) + g z / Z := fun z => by
      have hgz := (hg_pos z).ne'
      have hZn := hZ_pos.ne'
      field_simp [hgz, hZn]; ring
    simp_rw [hpt]
    exact (hsum_P0.sub (hw_sum.mul_left 2)).add hQ_sum
  have hsum_a1 : Summable (fun z : ℤ => if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) else 0) :=
    (hQ_sum.mul_left _).of_nonneg_of_le
      (fun z => by have := hg_pos z; split_ifs <;> positivity)
      (fun z => by have := hg_pos z; split_ifs <;> [exact le_rfl; positivity])
  have hsum_a2 : Summable (fun z : ℤ => if active z then 8 * δ_add ^ 2 / (Z * g_min) else 0) :=
    summable_of_ne_finset_zero (s := winS) fun z hz => by
      rw [if_neg]; rintro ⟨k, hk, hkz, _⟩
      exact hz (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkz⟩)
  have hsum_t : Summable (fun z : ℤ => if active z then (0 : ℝ) else g z / Z) :=
    hQ_sum.of_nonneg_of_le
      (fun z => by split_ifs <;> [exact le_rfl; exact div_nonneg (hg_pos z).le hZ_pos.le])
      (fun z => by split_ifs <;> [exact div_nonneg (hg_pos z).le hZ_pos.le; exact le_rfl])
  have hchi2_le : (∑' z : ℤ, (w z / W - g z / Z) ^ 2 / (g z / Z)) ≤
      δ_tail / Z + 8 * (δ_rel + δ_W) ^ 2 + 8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) := by
    have hsplit : ∀ z : ℤ,
        (if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) + 8 * δ_add ^ 2 / (Z * g_min) else g z / Z) =
        (if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) else 0) +
        (if active z then 8 * δ_add ^ 2 / (Z * g_min) else 0) +
        (if active z then 0 else g z / Z) := fun z => by split_ifs <;> ring
    have h1 : (∑' z : ℤ, (w z / W - g z / Z) ^ 2 / (g z / Z)) ≤
        (∑' z : ℤ, if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) else 0) +
        (∑' z : ℤ, if active z then 8 * δ_add ^ 2 / (Z * g_min) else 0) +
        (∑' z : ℤ, if active z then 0 else g z / Z) := by
      have hle := Summable.tsum_le_tsum hchi2_pt hsum_chi2
        (by simp_rw [hsplit]; exact (hsum_a1.add hsum_a2).add hsum_t)
      simp_rw [hsplit] at hle
      rw [Summable.tsum_add (hsum_a1.add hsum_a2) hsum_t, Summable.tsum_add hsum_a1 hsum_a2] at hle
      exact hle
    have hb1 : (∑' z : ℤ, if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) else 0) ≤
        8 * (δ_rel + δ_W) ^ 2 := by
      calc (∑' z : ℤ, if active z then 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) else 0)
          ≤ ∑' z : ℤ, 8 * (δ_rel + δ_W) ^ 2 * (g z / Z) :=
            Summable.tsum_le_tsum (fun z => by have := hg_pos z; split_ifs <;> [exact le_rfl; positivity])
              hsum_a1 (hQ_sum.mul_left _)
        _ = 8 * (δ_rel + δ_W) ^ 2 * ∑' z : ℤ, g z / Z := tsum_mul_left
        _ = 8 * (δ_rel + δ_W) ^ 2 := by rw [hQ_sum_one, mul_one]
    have hb2 : (∑' z : ℤ, if active z then 8 * δ_add ^ 2 / (Z * g_min) else 0) ≤
        8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) := by
      rw [tsum_eq_sum (s := winS) (fun z hz => by
        rw [if_neg]; rintro ⟨k, hk, hkz, _⟩
        exact hz (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkz⟩))]
      calc ∑ z ∈ winS, (if active z then 8 * δ_add ^ 2 / (Z * g_min) else 0)
          ≤ ∑ _z ∈ winS, (8 * δ_add ^ 2 / (Z * g_min)) :=
            Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; positivity]
        _ = (winS.card : ℝ) * (8 * δ_add ^ 2 / (Z * g_min)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ B : ℝ) * (8 * δ_add ^ 2 / (Z * g_min)) := by
            have hcard : winS.card ≤ 2 ^ B :=
              (Finset.card_image_le).trans (by rw [Finset.card_range])
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) := by ring
    have hb3 : (∑' z : ℤ, if active z then (0 : ℝ) else g z / Z) ≤ δ_tail / Z := by
      have heq : (∑' z : ℤ, if active z then (0 : ℝ) else g z / Z) =
          (∑' z : ℤ, if active z then (0 : ℝ) else g z) / Z := by
        rw [← tsum_div_const]; exact tsum_congr fun z => by split_ifs <;> simp
      rw [heq]; exact div_le_div_of_nonneg_right htail hZ_pos.le
    linarith
  linarith


theorem rv64Sample1D_compPmf_eq {B R : Nat} {c0 half : ℤ} (thresh : Nat → Nat)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192)
    (hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192))
    (z : ℤ) :
    let w : ℤ → ℝ := fun z =>
      if h : 0 ≤ z - (c0 - half) ∧ z - (c0 - half) < ((2 ^ B : Nat) : ℤ) then
        (thresh (z - (c0 - half)).toNat : ℝ) / (2 : ℝ) ^ 192
      else 0
    let W : ℝ := ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ 192
    let q : ℝ := 1 - ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192)
    compPmf (rv64Sample1D B R c0 half thresh) z =
      (if c0 = z then q ^ R else 0) + (w z / W) * (1 - q ^ R) :=
  rv64Sample1D_compPmf_eq_gen rfl thresh hB ht hP_pos z

theorem renyi2_sample1d_le {B R : Nat} {c0 half : ℤ} (thresh : Nat → Nat)
    (g : ℤ → ℝ) (hg_pos : ∀ z, 0 < g z) (hg_sum : Summable g)
    (hB : B ≤ 64) (ht : ∀ k < 2 ^ B, thresh k ≤ 2 ^ 192)
    (hP_pos : 0 < ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192))
    {δ_rel δ_add δ_W δ_tail g_min : ℝ}
    (hδr : 0 ≤ δ_rel) (hδa : 0 ≤ δ_add) (hδW0 : 0 ≤ δ_W) (hδW1 : δ_W ≤ 1 / 2)
    (hg_min_pos : 0 < g_min)
    (hsupp : ∀ k < 2 ^ B, 0 < thresh k →
      let z := c0 + (k : ℤ) - half
      |(thresh k : ℝ) / (2 : ℝ) ^ 192 - g z| ≤ δ_rel * g z + δ_add ∧ g_min ≤ g z)
    (hW_err : |(∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / (2 : ℝ) ^ 192) - (∑' z, g z)| ≤
      δ_W * (∑' z, g z))
    (htail : (∑' z : ℤ, if (∃ k : Nat, k < 2 ^ B ∧ c0 + (k : ℤ) - half = z ∧ 0 < thresh k) then (0 : ℝ) else g z) ≤
      δ_tail) :
    let Z := ∑' z, g z
    let q := 1 - ∑ k ∈ Finset.range (2 ^ B), (thresh k : ℝ) / ((2 ^ B : ℝ) * (2 : ℝ) ^ 192)
    Summable (fun z : ℤ => compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z)) ∧
    (∑' z : ℤ, compPmf (rv64Sample1D B R c0 half thresh) z ^ 2 / (g z / Z)) ≤
      1 + δ_tail / Z + 8 * (δ_rel + δ_W) ^ 2 +
        8 * (2 ^ B : ℝ) * δ_add ^ 2 / (Z * g_min) + q ^ R * (Z / g c0) :=
  renyi2_sample1d_le_gen rfl thresh g hg_pos hg_sum hB ht hP_pos hδr hδa hδW0 hδW1 hg_min_pos hsupp hW_err htail

-- =====================================================================
-- 3. Rényi-2 Chain Rule for `rv64KleinSample` & Ideal Transfer
-- =====================================================================

/-- **Rényi-2 Chain Rule for `rv64KleinLoop`**:
If at every step `u < m`, the 1D sampler `rv64Sample1D` (with center computed from the
already-sampled upper coordinates `w > u`) has Rényi-2 divergence `≤ r1` against
`q1d u cur z`, then the full `rv64KleinSample` has Rényi-2 divergence `≤ r1 ^ m` against
the product `∏ u : Fin m, q1d u.val x (x u)`! -/
theorem renyi2_kleinLoop_le (D : Nat → Int) (MU : Nat → Nat → Int) (pi_over_s2 pos m : Nat)
    (q1d : Nat → (Fin m → Int) → Int → ℝ)
    (hq_pos : ∀ u cur z, 0 < q1d u cur z)
    (hq_indep : ∀ u (cur1 cur2 : Fin m → Int) z,
      (∀ w : Fin m, u < w.val → cur1 w = cur2 w) → q1d u cur1 z = q1d u cur2 z)
    {r1 : ℝ} (hr1 : 0 ≤ r1)
    (h1d : ∀ (u : Nat) (_hu : u < m) (cur : Fin m → Int),
      let ctr := kleinCenterInt MU pos m u cur
      let comp := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 ctr)
        (2 ^ (AS18_KLEIN_B - 1))
        (s1dThresh AS18_KLEIN_B (kleinF ctr) (kleinPiOverSig2 D pi_over_s2 pos u))
      Summable (fun z : ℤ => compPmf comp z ^ 2 / q1d u cur z) ∧
      (∑' z : ℤ, compPmf comp z ^ 2 / q1d u cur z) ≤ r1) :
    ∀ (rem : Nat) (hrem : rem ≤ m) (cur : Fin m → Int),
      Summable (fun x : Fin m → Int =>
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem cur) x ^ 2 /
          ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1) ∧
      (∑' x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem cur) x ^ 2 /
          ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1) ≤ r1 ^ rem := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro _ cur
    have hpmf : ∀ x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m 0 cur) x = if cur = x then 1 else 0 := fun x => by
      unfold compPmf rv64KleinLoop
      rw [prEvent_pure]; split_ifs <;> simp
    have hprod1 : ∀ x : Fin m → Int,
        (∏ u : Fin m, if u.val < 0 then q1d u.val x (x u) else (1 : ℝ)) = 1 := fun _ => by simp
    simp_rw [hpmf, hprod1, div_one]
    refine ⟨summable_of_ne_finset_zero (s := {cur}) fun x hx => by
      simp only [Finset.mem_singleton] at hx; simp [Ne.symm hx], ?_⟩
    rw [tsum_eq_single cur (fun x hx => by simp [Ne.symm hx])]; simp
  | succ rem ih =>
    intro hrem cur
    let ctr := kleinCenterInt MU pos m rem cur
    let comp1 := rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 ctr)
      (2 ^ (AS18_KLEIN_B - 1))
      (s1dThresh AS18_KLEIN_B (kleinF ctr) (kleinPiOverSig2 D pi_over_s2 pos rem))
    -- Note that `rv64KleinLoop ... rem cur'` NEVER modifies coordinates `w ≥ rem`, so coordinate `rem`
    -- of the final output `x` is ALWAYS `z`!
    have hpres : ∀ (k : Nat) (c0 : Fin m → Int) (x : Fin m → Int),
        (∃ w : Fin m, k ≤ w.val ∧ c0 w ≠ x w) →
        Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m k c0}[y = x] = 0 := by
      intro k
      induction k with
      | zero =>
        intro c0 x ⟨w, _, hne⟩
        unfold rv64KleinLoop; rw [prEvent_pure]
        have : c0 ≠ x := fun h => hne (congrFun h w)
        simp [this]
      | succ k ihk =>
        intro c0 x ⟨w, hw, hne⟩
        unfold rv64KleinLoop
        rw [OracleComp.prEvent_bind_eq_tsum]
        have hzero : ∀ z : ℤ,
            Pr{let y ← rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R (kleinC0 (kleinCenterInt MU pos m k c0)) (2 ^ (AS18_KLEIN_B - 1)) (s1dThresh AS18_KLEIN_B (kleinF (kleinCenterInt MU pos m k c0)) (kleinPiOverSig2 D pi_over_s2 pos k))}[y = z] *
            Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m k (fun w' => if w'.val = k then z else c0 w')}[y = x] = 0 := fun z => by
          rw [ihk _ x ⟨w, by omega, by simp [show w.val ≠ k by omega, hne]⟩, mul_zero]
        simp_rw [hzero, tsum_zero]
    let remFin : Fin m := ⟨rem, by omega⟩
    have hpmf_step : ∀ x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x =
          compPmf comp1 (x remFin) *
            compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then x remFin else cur w)) x := fun x => by
      unfold compPmf
      conv_lhs => unfold rv64KleinLoop
      rw [OracleComp.prEvent_bind_eq_tsum]
      have hterm : ∀ z : ℤ,
          Pr{let y ← comp1}[y = z] *
            Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)}[y = x] =
          if z = x remFin then
            Pr{let y ← comp1}[y = x remFin] *
              Pr{let y ← rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then x remFin else cur w)}[y = x]
          else 0 := fun z => by
        by_cases hz : z = x remFin
        · subst hz; rw [if_pos rfl]
        · rw [if_neg hz]
          have h0 := hpres rem (fun w => if w.val = rem then z else cur w) x ⟨remFin, le_rfl, by simp [remFin, hz]⟩
          rw [h0, mul_zero]
      rw [tsum_congr hterm, tsum_ite_eq, ENNReal.toReal_mul]
    -- Partition `x : Fin m → Int` by `(z = x remFin, x)` — actually `e : (Fin m → Int) ≃ ℤ × { x // x remFin = 0 }`
    -- Even simpler: `e : (Fin m → Int) ≃ Σ z : ℤ, { x : Fin m → Int // x remFin = z }`!
    let eZ : (Σ z : ℤ, { x : Fin m → Int // x remFin = z }) ≃ (Fin m → Int) :=
      { toFun := fun p => p.2.1
        invFun := fun x => ⟨x remFin, ⟨x, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, h⟩⟩ => by cases h; rfl
        right_inv := fun _ => rfl }
    have hprod_split : ∀ x : Fin m → Int,
        (∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1) =
          q1d rem x (x remFin) * ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1 := fun x => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ remFin)]
      have hself : (if remFin.val < rem + 1 then q1d remFin.val x (x remFin) else 1) = q1d rem x (x remFin) := by
        simp [remFin]
      rw [hself]; congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ remFin)]
      have hself2 : (if remFin.val < rem then q1d remFin.val x (x remFin) else (1 : ℝ)) = 1 := by
        simp [remFin]
      rw [hself2, one_mul]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hne : u.val ≠ rem := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      by_cases hlt : u.val < rem
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg hlt]
    -- For every `z`, if `x` has `compPmf (loop rem cur') x ≠ 0`, then `x w = cur w` for all `w > rem`,
    -- so `q1d rem x (x remFin) = q1d rem cur (x remFin)`!
    have hfac_pt : ∀ x : Fin m → Int,
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x ^ 2 /
          (∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1) =
        (compPmf comp1 (x remFin) ^ 2 / q1d rem cur (x remFin)) *
          (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then x remFin else cur w)) x ^ 2 /
            ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1) := fun x => by
      rw [hpmf_step, hprod_split]
      by_cases hagree : ∀ w : Fin m, rem < w.val → cur w = x w
      · rw [hq_indep rem x cur (x remFin) (fun w hw => (hagree w hw).symm)]; ring
      · push Not at hagree
        obtain ⟨w, hw, hne⟩ := hagree
        have h0 : compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w' => if w'.val = rem then x remFin else cur w')) x = 0 := by
          unfold compPmf
          rw [hpres rem _ x ⟨w, by omega, by simp [show w.val ≠ rem by omega, hne]⟩, ENNReal.toReal_zero]
        rw [h0]; ring
    -- Apply `summable_sigma_of_nonneg` on `eZ`!
    have h1d_rem := h1d rem (by omega) cur
    have hfib_sum : ∀ z : ℤ,
        Summable (fun xf : { x : Fin m → Int // x remFin = z } =>
          (compPmf comp1 z ^ 2 / q1d rem cur z) *
            (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1)) := fun z =>
      ((ih (by omega) (fun w => if w.val = rem then z else cur w)).1.subtype _).mul_left _
    have hfib_le : ∀ z : ℤ,
        (∑' xf : { x : Fin m → Int // x remFin = z },
          (compPmf comp1 z ^ 2 / q1d rem cur z) *
            (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1)) ≤
        (compPmf comp1 z ^ 2 / q1d rem cur z) * r1 ^ rem := fun z => by
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (hq_pos rem cur z).le)
      have hle_all : (∑' xf : { x : Fin m → Int // x remFin = z },
            compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1) ≤
          ∑' x : Fin m → Int,
            compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) x ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val x (x u) else 1 :=
        Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun x _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num]))
          (fun _ => le_rfl)
          ((ih (by omega) _).1.subtype _) (ih (by omega) _).1
      exact hle_all.trans (ih (by omega) _).2
    have hsum_outer : Summable (fun z : ℤ =>
        ∑' xf : { x : Fin m → Int // x remFin = z },
          (compPmf comp1 z ^ 2 / q1d rem cur z) *
            (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
              ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1)) :=
      (h1d_rem.1.mul_right (r1 ^ rem)).of_nonneg_of_le
        (fun z => tsum_nonneg fun xf => mul_nonneg (div_nonneg (sq_nonneg _) (hq_pos _ _ _).le)
          (div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num])))
        hfib_le
    have hsum_sig : Summable (fun p : Σ z : ℤ, { x : Fin m → Int // x remFin = z } =>
        (compPmf comp1 p.1 ^ 2 / q1d rem cur p.1) *
          (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then p.1 else cur w)) p.2.1 ^ 2 /
            ∏ u : Fin m, if u.val < rem then q1d u.val p.2.1 (p.2.1 u) else 1)) :=
      (summable_sigma_of_nonneg (fun p => mul_nonneg (div_nonneg (sq_nonneg _) (hq_pos _ _ _).le)
        (div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun u _ => by split_ifs <;> [exact (hq_pos _ _ _).le; norm_num])))).mpr
        ⟨hfib_sum, hsum_outer⟩
    have hsum_all : Summable (fun x : Fin m → Int =>
        compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x ^ 2 /
          ∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1) := by
      refine (eZ.summable_iff).mp ?_
      exact hsum_sig.congr fun ⟨z, ⟨x, hx⟩⟩ => by
        dsimp only [Function.comp_apply, eZ, Equiv.coe_fn_mk]
        rw [hfac_pt x, hx]
    refine ⟨hsum_all, ?_⟩
    calc (∑' x : Fin m → Int,
            compPmf (rv64KleinLoop D MU pi_over_s2 pos m (rem + 1) cur) x ^ 2 /
              ∏ u : Fin m, if u.val < rem + 1 then q1d u.val x (x u) else 1)
        = ∑' p : Σ z : ℤ, { x : Fin m → Int // x remFin = z },
            (compPmf comp1 p.1 ^ 2 / q1d rem cur p.1) *
              (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then p.1 else cur w)) p.2.1 ^ 2 /
                ∏ u : Fin m, if u.val < rem then q1d u.val p.2.1 (p.2.1 u) else 1) := by
          rw [← eZ.tsum_eq]
          exact tsum_congr fun ⟨z, ⟨x, hx⟩⟩ => by dsimp only [eZ, Equiv.coe_fn_mk]; rw [hfac_pt x, hx]
      _ = ∑' z : ℤ, ∑' xf : { x : Fin m → Int // x remFin = z },
            (compPmf comp1 z ^ 2 / q1d rem cur z) *
              (compPmf (rv64KleinLoop D MU pi_over_s2 pos m rem (fun w => if w.val = rem then z else cur w)) xf.1 ^ 2 /
                ∏ u : Fin m, if u.val < rem then q1d u.val xf.1 (xf.1 u) else 1) :=
          hsum_sig.tsum_sigma' hfib_sum
      _ ≤ ∑' z : ℤ, (compPmf comp1 z ^ 2 / q1d rem cur z) * r1 ^ rem :=
          Summable.tsum_le_tsum hfib_le hsum_outer (h1d_rem.1.mul_right (r1 ^ rem))
      _ = (∑' z : ℤ, compPmf comp1 z ^ 2 / q1d rem cur z) * r1 ^ rem := tsum_mul_right
      _ ≤ r1 * r1 ^ rem := mul_le_mul_of_nonneg_right h1d_rem.2 (pow_nonneg hr1 rem)
      _ = r1 ^ (rem + 1) := (pow_succ' r1 rem).symm

/-- **Klein Smoothing Rényi-2 Transfer**:
If `R_2(kleinComp ‖ gaussRhoR R s / Zprod) ≤ r_samp` and `Zprod x ∈ [(1 - η)^d * C, (1 + η)^d * C]`
with `∑' x, gaussRhoR R s x / Zprod x = 1`, then
`R_2(kleinComp ‖ gaussRhoR R s / Z_L) ≤ ((1 + η) / (1 - η)) ^ d * r_samp`! -/
theorem renyi2_klein_to_ideal {d : Nat} {R : Matrix (Fin d) (Fin d) ℝ} (hdet : R.det ≠ 0)
    {s C η r_samp : ℝ} (hs : 0 < s) (hC : 0 < C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (Zprod : (Fin d → Int) → ℝ)
    (hZ_lo : ∀ x, (1 - η) ^ d * C ≤ Zprod x)
    (hZ_hi : ∀ x, Zprod x ≤ (1 + η) ^ d * C)
    (hnorm1 : ∑' x : Fin d → Int, gaussRhoR R s x / Zprod x = 1)
    (kleinComp : ProbComp (Fin d → Int))
    (hsum_s : Summable (fun x : Fin d → Int => compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Zprod x)))
    (hr_s : ∑' x : Fin d → Int, compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Zprod x) ≤ r_samp) :
    let Z_L := ∑' x : Fin d → Int, gaussRhoR R s x
    Summable (fun x : Fin d → Int => compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Z_L)) ∧
    (∑' x : Fin d → Int, compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Z_L)) ≤
      ((1 + η) / (1 - η)) ^ d * r_samp := by
  intro Z_L
  have h1m : 0 < 1 - η := by linarith
  have h1p : 0 < 1 + η := by linarith
  have hZpos : ∀ x, 0 < Zprod x := fun x => lt_of_lt_of_le (mul_pos (pow_pos h1m d) hC) (hZ_lo x)
  have hsum_g := summable_gaussRhoR hdet hs
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRhoR_pos R s 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRhoR_pos _ _ _).le)
  have hsum_p : Summable (fun x : Fin d → Int => gaussRhoR R s x / Zprod x) :=
    (hsum_g.div_const ((1 - η) ^ d * C)).of_nonneg_of_le
      (fun x => div_nonneg (gaussRhoR_pos _ _ _).le (hZpos x).le)
      (fun x => div_le_div_of_nonneg_left (gaussRhoR_pos _ _ _).le (mul_pos (pow_pos h1m d) hC) (hZ_lo x))
  have hZL_hi : Z_L ≤ (1 + η) ^ d * C := by
    have hle : ∀ x : Fin d → Int, gaussRhoR R s x / ((1 + η) ^ d * C) ≤ gaussRhoR R s x / Zprod x := fun x =>
      div_le_div_of_nonneg_left (gaussRhoR_pos _ _ _).le (hZpos x) (hZ_hi x)
    have hts := Summable.tsum_le_tsum hle (hsum_g.div_const _) hsum_p
    rw [hnorm1, tsum_div_const] at hts
    exact (div_le_one (mul_pos (pow_pos h1p d) hC)).mp hts
  have hpt : ∀ x : Fin d → Int,
      compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Z_L) ≤
        ((1 + η) / (1 - η)) ^ d * (compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Zprod x)) := fun x => by
    have hrat : Z_L / Zprod x ≤ ((1 + η) / (1 - η)) ^ d := by
      rw [div_pow, div_le_div_iff₀ (hZpos x) (pow_pos h1m d)]
      have := mul_le_mul hZL_hi (hZ_lo x) (mul_pos (pow_pos h1m d) hC).le (mul_pos (pow_pos h1p d) hC).le
      nlinarith [hC]
    have heq : compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Z_L) =
        (Z_L / Zprod x) * (compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Zprod x)) := by
      field_simp [(gaussRhoR_pos R s x).ne', hZL_pos.ne', (hZpos x).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hrat
      (div_nonneg (sq_nonneg _) (div_nonneg (gaussRhoR_pos _ _ _).le (hZpos x).le))
  have hsum_L : Summable (fun x : Fin d → Int => compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Z_L)) :=
    (hsum_s.mul_left (((1 + η) / (1 - η)) ^ d)).of_nonneg_of_le
      (fun x => div_nonneg (sq_nonneg _) (div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le))
      hpt
  refine ⟨hsum_L, ?_⟩
  calc (∑' x : Fin d → Int, compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Z_L))
      ≤ ∑' x : Fin d → Int, ((1 + η) / (1 - η)) ^ d * (compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Zprod x)) :=
        Summable.tsum_le_tsum hpt hsum_L (hsum_s.mul_left _)
    _ = ((1 + η) / (1 - η)) ^ d * ∑' x : Fin d → Int, compPmf kleinComp x ^ 2 / (gaussRhoR R s x / Zprod x) :=
        tsum_mul_left
    _ ≤ ((1 + η) / (1 - η)) ^ d * r_samp :=
        mul_le_mul_of_nonneg_left hr_s (pow_nonneg (div_nonneg h1p.le h1m.le) d)

end HermiteSVP.AS18
