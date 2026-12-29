import Submission.GenFPBkzInsert
import Submission.GenFPBkzEnum
import Submission.GenAS18Oracle
import Submission.AS18OracleSound
import Submission.FPBkzConv

/-!
# Certified RV64IM Randomized AS18 BKZ-44 Solver (`as18_bkz_run`, `2714..2760` & `run_as18_bkz_main`)

Composes `run_fplll_prologue`, `run_fplll_run`, `run_fpbkz_enum` (`m ≤ 26`),
`run_as18_oracle` (`27 ≤ m ≤ 44`), `run_fpbkz_insert`, and `run_fplll_epilogue`
into the full certified 12-tour BKZ-44 solver achieving:
- All-paths resource bound `withinResources (cyAS18BkzMain k inL outL + 1)`
- Success probability `≥ 99 / 100` (union-bounding `≤ 456` AS18 oracle calls,
  each failing with probability `≤ 1 / 50000`)
- On success: `SameRowLat Bf B0`, `(Matrix.of Bf).det ≠ 0`, and
  `(bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))`
  (i.e. `γ_64 ≤ 5.15`) for every `1 ≤ k ≤ 64`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators ENNReal
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.FPBkz HermiteSVP.AS18 OracleComp

-- =====================================================================
-- 1. `RandSpec` Support Transfer & Boolean Union-Bound Combinators
-- =====================================================================

private theorem prEvent_eq_zero_of_not_prob_one {α : Type} (c : ProbComp α) {P : α → Prop}
    (h1 : Pr{let x ← c}[P x] = 1) {a : α} (hna : ¬ P a) :
    Pr{let y ← c}[y = a] = 0 := by
  classical
  rw [OracleComp.prEvent_eq_tsum_ite] at h1
  have htot := OracleComp.tsum_prEvent_eq_one c
  have hadd : (∑' y, if P y then Pr{let z ← c}[z = y] else 0) +
      (∑' y, if ¬ P y then Pr{let z ← c}[z = y] else 0) = 1 := by
    rw [← ENNReal.tsum_add]
    exact (tsum_congr fun y => by by_cases hy : P y <;> simp [hy]).trans htot
  rw [h1] at hadd
  have h0 : (∑' y, if ¬ P y then Pr{let z ← c}[z = y] else 0) = 0 :=
    ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hadd)
  have hle := ENNReal.le_tsum a (f := fun y => if ¬ P y then Pr{let z ← c}[z = y] else 0)
  rw [if_pos hna, h0] at hle
  exact le_antisymm hle bot_le

/-- If `Pr{let x ← comp}[P x] = 1`, then `RandSpec` can strengthen `Post a sf` with `P a`
on every execution path in `support`! -/
theorem RandSpec.strengthen_prob_one {regions : MemoryRegions} {s : State} {S C : Nat}
    {α : Type} {comp : ProbComp α} {Post : α → State → Prop}
    (h : RandSpec regions s S C comp Post) {P : α → Prop}
    (hP : Pr{let x ← comp}[P x] = 1) :
    RandSpec regions s S C comp (fun a sf => P a ∧ Post a sf) := by
  obtain ⟨run, hfst, hsupp, hsupp_ex, hdist_ex⟩ := h.exists_run
  refine ⟨⟨run, hfst, fun p hp => ?_, hsupp_ex, hdist_ex⟩⟩
  obtain ⟨hst, hcyc, hPost⟩ := hsupp p hp
  refine ⟨hst, hcyc, ?_, hPost⟩
  by_contra hnp
  have h0 : Pr{let y ← comp}[y = p.1] = 0 := prEvent_eq_zero_of_not_prob_one comp hP hnp
  have h0_map : Pr{let y ← Prod.fst <$> run}[y = p.1] = 0 := by
    let : MeasurableSpace α := ⊤
    rw [prEvent_eq_evalDist_of_discrete, hfst, ← prEvent_eq_evalDist_of_discrete]
    exact h0
  have h0_run : Pr{let q ← run}[q.1 = p.1] = 0 := by
    rwa [prEvent_map] at h0_map
  have hle_p : Pr{let q ← run}[q = p] ≤ Pr{let q ← run}[q.1 = p.1] :=
    prEvent_mono_of_support run _ _ (fun q _ hq => congrArg Prod.fst hq)
  have hp_zero : Pr{let q ← run}[q = p] = 0 := le_antisymm (hle_p.trans h0_run.le) bot_le
  exact ((OracleComp.mem_support_iff_prEvent_ne_zero run p).mp hp) hp_zero

/-- From `ENNReal.ofReal (1 - e) ≤ Pr{let a ← c}[E a]` (with `0 ≤ e ≤ 1`),
deduce `Pr{let a ← c}[¬ E a] ≤ ENNReal.ofReal e`. -/
private theorem prEvent_not_le_of_ge {α : Type} (c : ProbComp α) (E : α → Prop)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hge : ENNReal.ofReal (1 - e) ≤ Pr{let a ← c}[E a]) :
    Pr{let a ← c}[¬ E a] ≤ ENNReal.ofReal e := by
  classical
  have htot : Pr{let a ← c}[E a] + Pr{let a ← c}[¬ E a] = 1 := by
    rw [OracleComp.prEvent_eq_tsum_ite c E, OracleComp.prEvent_eq_tsum_ite c (fun a => ¬ E a),
        ← ENNReal.tsum_add]
    exact (tsum_congr fun a => by by_cases h : E a <;> simp [h]).trans (OracleComp.tsum_prEvent_eq_one c)
  have hone : ENNReal.ofReal (1 - e) + ENNReal.ofReal e = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) he0, sub_add_cancel, ENNReal.ofReal_one]
  have hsum : ENNReal.ofReal (1 - e) + Pr{let a ← c}[¬ E a] ≤
      ENNReal.ofReal (1 - e) + ENNReal.ofReal e := by
    calc ENNReal.ofReal (1 - e) + Pr{let a ← c}[¬ E a]
        ≤ Pr{let a ← c}[E a] + Pr{let a ← c}[¬ E a] := add_le_add hge le_rfl
      _ = 1 := htot
      _ = ENNReal.ofReal (1 - e) + ENNReal.ofReal e := hone.symm
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum

/-- From `Pr{let b ← c}[b = false] ≤ ENNReal.ofReal e` (`0 ≤ e ≤ 1`),
deduce `ENNReal.ofReal (1 - e) ≤ Pr{let b ← c}[b = true]`. -/
private theorem prEvent_true_ge_of_false_le (c : ProbComp Bool) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hle : Pr{let b ← c}[b = false] ≤ ENNReal.ofReal e) :
    ENNReal.ofReal (1 - e) ≤ Pr{let b ← c}[b = true] := by
  have htot : Pr{let b ← c}[b = true] + Pr{let b ← c}[b = false] = 1 := by
    rw [OracleComp.prEvent_eq_tsum_ite c (· = true), OracleComp.prEvent_eq_tsum_ite c (· = false),
        ← ENNReal.tsum_add]
    exact (tsum_congr fun b => by cases b <;> simp).trans (OracleComp.tsum_prEvent_eq_one c)
  have hone : ENNReal.ofReal (1 - e) + ENNReal.ofReal e = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) he0, sub_add_cancel, ENNReal.ofReal_one]
  have hsum : ENNReal.ofReal (1 - e) + Pr{let b ← c}[b = false] ≤
      Pr{let b ← c}[b = true] + Pr{let b ← c}[b = false] := by
    rw [htot, ← hone]
    exact add_le_add le_rfl hle
  have hne : Pr{let b ← c}[b = false] ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact (ENNReal.add_le_add_iff_right hne).mp hsum

/-- Union bound for sequential boolean `ProbComp`s:
if `Pr[c1 = false] ≤ e1` and `∀ a, a = true → Pr[c2 a = false] ≤ e2`
and `∀ a, a = false → Pr[c2 a = false] ≤ 1`, wait: even simpler, if `c2 true` fails
with prob `≤ e2` and `c2 false` returns `false`, then `Pr[(c1 >>= c2) = false] ≤ e1 + e2`! -/
private theorem prEvent_false_bind_le (c1 : ProbComp Bool) (c2 : Bool → ProbComp Bool)
    {e1 e2 : ℝ≥0∞}
    (h1 : Pr{let a ← c1}[a = false] ≤ e1)
    (h2 : Pr{let b ← c2 true}[b = false] ≤ e2) :
    Pr{let b ← (c1 >>= c2)}[b = false] ≤ e1 + e2 := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  have hts : (∑' a : Bool, Pr{let x ← c1}[x = a] * Pr{let b ← c2 a}[b = false]) =
      Pr{let x ← c1}[x = false] * Pr{let b ← c2 false}[b = false] +
      Pr{let x ← c1}[x = true] * Pr{let b ← c2 true}[b = false] := by
    rw [tsum_fintype, Fintype.sum_bool, add_comm]
  rw [hts]
  have hle1 : Pr{let b ← c2 false}[b = false] ≤ 1 := by
    rw [OracleComp.prEvent_eq_tsum_ite]
    exact (ENNReal.tsum_le_tsum fun x => by split_ifs <;> [exact le_rfl; exact bot_le]).trans
      (OracleComp.tsum_prEvent_eq_one _).le
  have hle_t : Pr{let x ← c1}[x = true] ≤ 1 := by
    rw [OracleComp.prEvent_eq_tsum_ite]
    exact (ENNReal.tsum_le_tsum fun x => by split_ifs <;> [exact le_rfl; exact bot_le]).trans
      (OracleComp.tsum_prEvent_eq_one _).le
  have ha : Pr{let x ← c1}[x = false] * Pr{let b ← c2 false}[b = false] ≤ e1 :=
    (mul_le_mul' h1 hle1).trans (by simp)
  have hb : Pr{let x ← c1}[x = true] * Pr{let b ← c2 true}[b = false] ≤ e2 :=
    (mul_le_mul' hle_t h2).trans (by simp)
  exact add_le_add ha hb

/-- Map a `ProbComp Bool` through `&&` with a fresh step that fails with probability `≤ e2`. -/
private theorem prEvent_false_and_bind_le (c1 : ProbComp Bool) (c2 : ProbComp Bool)
    {e1 e2 : ℝ≥0∞}
    (h1 : Pr{let a ← c1}[a = false] ≤ e1)
    (h2 : Pr{let b ← c2}[b = false] ≤ e2) :
    Pr{let r ← (do let a ← c1; let b ← c2; return (a && b))}[r = false] ≤ e1 + e2 := by
  have hstep : (do let a ← c1; let b ← c2; return (a && b)) =
      (c1 >>= fun a => (fun b => a && b) <$> c2) := by
    simp [map_eq_bind_pure_comp]
  rw [hstep]
  refine prEvent_false_bind_le c1 (fun a => (fun b => a && b) <$> c2) h1 ?_
  rw [prEvent_map]
  simpa using h2

private theorem support_bind_congr_of_support {α β : Type} (mx : ProbComp α)
    (f g : α → ProbComp β) (h : ∀ a ∈ support mx, support (f a) = support (g a)) :
    support (mx >>= f) = support (mx >>= g) := by
  ext b
  simp only [support_bind, Set.mem_iUnion, exists_prop]
  exact exists_congr fun a => and_congr_right fun ha => by rw [h a ha]

private theorem RandSpec.of_det {regions : MemoryRegions} {s sf : State} {S C : Nat}
    {Post : Bool → State → Prop}
    (h : GuardedRunsLe regions s sf S C) (hP : Post true sf) :
    RandSpec regions s S C (pure true) Post := by
  have h1 := (h.toRandSpec.map (fun _ => true)).weaken le_rfl le_rfl
    (fun b st ⟨_, hb, hst⟩ => by subst hb; subst hst; exact hP)
  simpa [map_pure] using h1

/-- State-dependent sequential composition of boolean `RandSpec`s with union-bound error! -/
private theorem RandSpec.bind_bool_state {regions : MemoryRegions} {s : State} {S1 C1 S2 C2 : Nat}
    {comp1 : ProbComp Bool} {Post1 : Bool → State → Prop}
    {Post2 : Bool → State → Bool → State → Prop} {e1 e2 : ℝ≥0∞}
    (h1 : RandSpec regions s S1 C1 comp1 Post1)
    (he1 : Pr{let a ← comp1}[a = false] ≤ e1)
    (h2 : ∀ a s1, Post1 a s1 →
      ∃ comp2 : ProbComp Bool,
        Pr{let b ← comp2}[b = false] ≤ e2 ∧
        RandSpec regions s1 S2 C2 comp2 (Post2 a s1)) :
    ∃ comp : ProbComp Bool,
      Pr{let ok ← comp}[ok = false] ≤ e1 + e2 ∧
      RandSpec regions s (S1 + S2) (C1 + C2) comp
        (fun ok sf => ∃ a s1 b, ok = (a && b) ∧ Post2 a s1 b sf) := by
  classical
  obtain ⟨run1, hfst1, hsupp1, hsupp_ex1, hdist_ex1⟩ := h1.exists_run
  have hrun2_ex : ∀ a s1, ∃ run2 : ProbComp (Bool × State × Nat × Nat),
      Post1 a s1 →
        Pr{let q ← run2}[q.1 = false] ≤ e2 ∧
        (∀ q ∈ support run2, q.2.2.1 ≤ S2 ∧ q.2.2.2 ≤ C2 ∧ Post2 a s1 q.1 q.2.1) ∧
        (∀ fuel, S2 ≤ fuel →
          support (executeRandomized image fuel s1 (some regions)) =
            support (do
              let q ← run2
              return (← executeRandomized image (fuel - q.2.2.1) q.2.1 (some regions)).charge q.2.2.2)) ∧
        (∀ fuel, S2 ≤ fuel → ∀ [MeasurableSpace Execution],
          𝒟[executeRandomized image fuel s1 (some regions)] =
            𝒟[do
              let q ← run2
              return (← executeRandomized image (fuel - q.2.2.1) q.2.1 (some regions)).charge q.2.2.2]) := by
    intro a s1
    by_cases hP : Post1 a s1
    · obtain ⟨comp2, he2, hr2_spec⟩ := h2 a s1 hP
      obtain ⟨r2, hfst2, hsupp2, hsupp_ex2, hdist_ex2⟩ := hr2_spec.exists_run
      have hr2_err : Pr{let q ← r2}[q.1 = false] ≤ e2 := by
        have hmap : Pr{let b ← Prod.fst <$> r2}[b = false] = Pr{let b ← comp2}[b = false] := by
          let : MeasurableSpace Bool := ⊤
          rw [prEvent_eq_evalDist_of_discrete, hfst2, ← prEvent_eq_evalDist_of_discrete]
        rw [prEvent_map] at hmap
        exact hmap.le.trans he2
      exact ⟨r2, fun _ => ⟨hr2_err, hsupp2, hsupp_ex2, hdist_ex2⟩⟩
    · exact ⟨pure (false, s1, 0, 0), fun h => absurd h hP⟩
  choose run2 hrun2 using hrun2_ex
  let run : ProbComp (Bool × State × Nat × Nat) := do
    let p ← run1
    let q ← run2 p.1 p.2.1
    return (p.1 && q.1, q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)
  let comp : ProbComp Bool := Prod.fst <$> run
  refine ⟨comp, ?_, ⟨⟨run, rfl, ?_, ?_, ?_⟩⟩⟩
  · -- Error union bound
    dsimp only [comp]
    rw [prEvent_map]
    have hrun_err : Pr{let x ← run}[x.1 = false] =
        ∑' p, Pr{let p' ← run1}[p' = p] *
          Pr{let q ← run2 p.1 p.2.1}[(p.1 && q.1) = false] := by
      dsimp only [run]
      rw [OracleComp.prEvent_bind_eq_tsum]
      refine tsum_congr fun p => congrArg (Pr{let p' ← run1}[p' = p] * ·) ?_
      rw [OracleComp.prEvent_bind_eq_tsum]
      simp only [prEvent_pure]
      rw [OracleComp.prEvent_eq_tsum_ite]
      refine tsum_congr fun q => by
        by_cases h : (p.1 && q.1) = false <;> simp [h]
    rw [hrun_err]
    have hterm : ∀ p, Pr{let p' ← run1}[p' = p] * Pr{let q ← run2 p.1 p.2.1}[(p.1 && q.1) = false] ≤
        (if p.1 = false then Pr{let p' ← run1}[p' = p] else 0) +
        Pr{let p' ← run1}[p' = p] * e2 := by
      intro p
      by_cases hsup : p ∈ support run1
      · cases hp1 : p.1
        · have hle1 : Pr{let q ← run2 false p.2.1}[(false && q.1) = false] ≤ 1 := by
            rw [OracleComp.prEvent_eq_tsum_ite]
            exact (ENNReal.tsum_le_tsum fun x => by split_ifs <;> [exact le_rfl; exact bot_le]).trans
              (OracleComp.tsum_prEvent_eq_one _).le
          simp only [↓reduceIte]
          exact ((mul_le_mul' le_rfl hle1).trans (by simp)).trans le_self_add
        · simp only [Bool.true_and, Bool.true_eq_false, ↓reduceIte, zero_add]
          have hP1 := (hsupp1 p hsup).2.2
          rw [hp1] at hP1
          exact mul_le_mul' le_rfl (hrun2 true p.2.1 hP1).1
      · have hp0 : Pr{let p' ← run1}[p' = p] = 0 :=
          prEvent_eq_zero_of_not_mem_support run1 hsup
        rw [hp0]; simp
    calc ∑' p, Pr{let p' ← run1}[p' = p] * Pr{let q ← run2 p.1 p.2.1}[(p.1 && q.1) = false]
        ≤ ∑' p, ((if p.1 = false then Pr{let p' ← run1}[p' = p] else 0) +
            Pr{let p' ← run1}[p' = p] * e2) := ENNReal.tsum_le_tsum hterm
      _ = (∑' p, if p.1 = false then Pr{let p' ← run1}[p' = p] else 0) +
            (∑' p, Pr{let p' ← run1}[p' = p] * e2) := ENNReal.tsum_add
      _ = Pr{let p ← run1}[p.1 = false] + (∑' p, Pr{let p' ← run1}[p' = p]) * e2 := by
            rw [← OracleComp.prEvent_eq_tsum_ite, ENNReal.tsum_mul_right]
      _ = Pr{let a ← Prod.fst <$> run1}[a = false] + 1 * e2 := by
            rw [prEvent_map, OracleComp.tsum_prEvent_eq_one]
      _ = Pr{let a ← comp1}[a = false] + e2 := by
            let : MeasurableSpace Bool := ⊤
            rw [one_mul, prEvent_eq_evalDist_of_discrete, hfst1, ← prEvent_eq_evalDist_of_discrete]
      _ ≤ e1 + e2 := add_le_add he1 le_rfl
  · -- Support invariant
    intro r hr
    simp only [run, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    obtain ⟨hst1, hcyc1, hP1⟩ := hsupp1 p hp
    obtain ⟨hst2, hcyc2, hP2⟩ := (hrun2 p.1 p.2.1 hP1).2.1 q hq
    exact ⟨Nat.add_le_add hst1 hst2, Nat.add_le_add hcyc1 hcyc2, p.1, p.2.1, q.1, rfl, hP2⟩
  · -- Support factorization
    intro fuel hfuel
    have hfuel1 : S1 ≤ fuel := (Nat.le_add_right S1 S2).trans hfuel
    rw [hsupp_ex1 fuel hfuel1]
    simp only [run, bind_assoc, pure_bind]
    refine support_bind_congr_of_support run1 _ _ fun p hp => ?_
    obtain ⟨hst1, _, hP1⟩ := hsupp1 p hp
    have hfuel2 : S2 ≤ fuel - p.2.2.1 := by omega
    have h2s := (hrun2 p.1 p.2.1 hP1).2.2.1 (fuel - p.2.2.1) hfuel2
    have hmap_supp : ∀ (mx my : ProbComp Execution) (c : Nat),
        support mx = support my →
        support (do let r ← mx; pure (r.charge c)) = support (do let r ← my; pure (r.charge c)) := by
      intro mx my c hsm; simp only [support_bind, hsm]
    rw [hmap_supp _ _ p.2.2.2 h2s]
    congr 1; rw [bind_assoc]; congr 1; funext q
    rw [bind_assoc, Nat.sub_add_eq]; congr 1; funext r
    rw [pure_bind, Execution.charge_charge]
  · -- EvalDist factorization
    intro fuel hfuel _
    have hfuel1 : S1 ≤ fuel := (Nat.le_add_right S1 S2).trans hfuel
    rw [hdist_ex1 fuel hfuel1]
    simp only [run, bind_assoc, pure_bind]
    refine evalDist_bind_congr_of_support run1 _ _ fun p hp => ?_
    obtain ⟨hst1, _, hP1⟩ := hsupp1 p hp
    have hfuel2 : S2 ≤ fuel - p.2.2.1 := by omega
    have hchg := evalDist_bind_congr_left_of_forall
      ((hrun2 p.1 p.2.1 hP1).2.2.2 (fuel - p.2.2.1) hfuel2)
      (fun r : Execution => pure (r.charge p.2.2.2))
    rw [hchg]
    have hbind_eq :
        (do let q ← run2 p.1 p.2.1
            let r ← (do let __do_lift ← executeRandomized image (fuel - p.2.2.1 - q.2.2.1) q.2.1 (some regions)
                        pure (__do_lift.charge q.2.2.2))
            pure (r.charge p.2.2.2)) =
        (do let q ← run2 p.1 p.2.1
            let __do_lift ← executeRandomized image (fuel - (p.2.2.1 + q.2.2.1)) q.2.1 (some regions)
            pure (__do_lift.charge (p.2.2.2 + q.2.2.2))) := by
      simp only [bind_assoc, pure_bind]
      congr 1; funext q; rw [Nat.sub_add_eq]; congr 1; funext r
      simp only [Execution.charge_charge]
    simp only [bind_assoc, pure_bind] at hbind_eq ⊢
    exact congrArg (fun c => 𝒟[c]) hbind_eq

-- =====================================================================
-- 2. Pure BKZ-44 & 1-Step Prefix AEPS Mathematical Bridges
-- =====================================================================

private theorem pow_alpha_63_le_29 : (339 / 250 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 29 := by
  have h1 : (339 / 250 : ℚ) ^ 64 ≤ 291487631 := by norm_num
  have h2 : (291487631 : ℚ) ≤ (2 : ℚ) ^ 29 := by norm_num
  calc (339 / 250 : ℚ) ^ 63 ≤ (339 / 250 : ℚ) ^ 64 := pow_le_pow_right₀ (by norm_num) (by decide)
    _ ≤ (2 : ℚ) ^ 29 := h1.trans h2

private theorem pow_alpha_37_le_17 : (339 / 250 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 17 := by
  have h1 : (339 / 250 : ℚ) ^ 37 ≤ (2 : ℚ) ^ 17 := by norm_num
  exact h1

private theorem pow_alpha_63_mul_65_le_36 :
    (65 : ℚ) * (339 / 250 : ℚ) ^ 63 ≤ (2 : ℚ) ^ 36 := by
  calc (65 : ℚ) * (339 / 250 : ℚ) ^ 63
      ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 29 :=
        mul_le_mul (by norm_num) pow_alpha_63_le_29 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 36 := by rw [← pow_add]

/-- From any LLL-reduced basis `B` of the same row lattice as `B0` (with `rowSqQ B0 r ≤ 2^70`),
derives all GSO, row-norm, `MU`, and `D` bounds required by `run_fpbkz_enum`, `run_as18_oracle`,
`rv64AS18Oracle_sound`, and `run_fpbkz_insert`. -/
private theorem bkz44_lll_bounds {k : Nat} (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    {B B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    (∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108) ∧
    (∀ pos (hpos : pos < k) r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108 * gsSqQ B pos hpos) ∧
    (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 107) ∧
    (∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P) ∧
    (∀ j < k, 0 < D j ∧ D j < (2 : Int) ^ 600) ∧
    (∀ j < k, (D j : ℝ) ≤ (2 : ℝ) ^ 550) ∧
    (∀ pos, pos ≤ 37 → pos < k → (2 : Int) ^ 366 ≤ D pos) := by
  have halpha1 : (1 : ℚ) ≤ 339 / 250 := by norm_num
  have hgs_all := gsSqQ_le_of_sameRowLat_lll hk1 B B0 inv.hdet hdet0 hsame halpha1 hrows0 inv.hlov
  have hpow_le : ∀ t, t ≤ 63 → (339 / 250 : ℚ) ^ t ≤ (2 : ℚ) ^ 29 := fun t ht =>
    (pow_le_pow_right₀ halpha1 ht).trans pow_alpha_63_le_29
  have hgs_ub : ∀ r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108 := by
    intro r hr
    calc gsSqQ B r hr ≤ (339 / 250 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 70 := hgs_all r hr
      _ ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right (hpow_le _ (by omega)) (by positivity)
      _ = (2 : ℚ) ^ 99 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 108 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hgs_ratio : ∀ pos (hpos : pos < k) r (hr : r < k), gsSqQ B r hr ≤ (2 : ℚ) ^ 108 * gsSqQ B pos hpos := by
    intro pos hpos r hr
    have hgp_nn : 0 ≤ gsSqQ B pos hpos := (bStar_props B inv.hdet pos hpos).2.1.le
    by_cases hlt : r ≤ pos
    · have hr1 := fp_gsSqQ_ratio inv hlt hpos
      have hpow225 : (339 / 250 : ℚ) ^ (pos - r) ≤ (2 : ℚ) ^ 108 :=
        (hpow_le _ (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide))
      exact hr1.trans (mul_le_mul_of_nonneg_right hpow225 hgp_nn)
    · have hlow := fp_gsSqQ_lower inv hpos
      have hup := hgs_all r hr
      have hsum_le : k - 1 - r + pos ≤ 63 := by omega
      have h1 : gsSqQ B r hr ≤ ((339 / 250 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 70) *
          ((339 / 250 : ℚ) ^ pos * gsSqQ B pos hpos) :=
        hup.trans (le_mul_of_one_le_right (by positivity) hlow)
      have heq : ((339 / 250 : ℚ) ^ (k - 1 - r) * (2 : ℚ) ^ 70) *
          ((339 / 250 : ℚ) ^ pos * gsSqQ B pos hpos) =
          ((339 / 250 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 70) * gsSqQ B pos hpos := by
        rw [pow_add]; ring
      rw [heq] at h1
      have hcoef : (339 / 250 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 70 ≤ (2 : ℚ) ^ 108 := by
        calc (339 / 250 : ℚ) ^ (k - 1 - r + pos) * (2 : ℚ) ^ 70
            ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right (hpow_le _ hsum_le) (by positivity)
          _ = (2 : ℚ) ^ 99 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 108 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hgp_nn)
  have hB_sq : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 107 := by
    have hmu1 : ∀ a b (ha : a < k) (hb : b < a), |gsMuQ B a b ha (by omega)| ≤ 1 :=
      fun a b ha hb => (inv.hmu a b ha hb).trans (by norm_num)
    have hrow_all := rowSqQ_le_of_sameRowLat_lll hk1 B B0 inv.hdet hdet0 hsame (by positivity) halpha1 hrows0 hmu1 inv.hlov
    intro r hr
    have hkQ : 1 + (k : ℚ) ≤ 65 := by exact_mod_cast (show 1 + k ≤ 65 by omega)
    have hpow_k : (339 / 250 : ℚ) ^ (k - 1) ≤ (339 / 250 : ℚ) ^ 63 := pow_le_pow_right₀ halpha1 (by omega)
    calc rowSqQ B r hr ≤ (1 + (k : ℚ)) * (339 / 250 : ℚ) ^ (k - 1) * (2 : ℚ) ^ 70 := hrow_all r hr
      _ ≤ (65 : ℚ) * (339 / 250 : ℚ) ^ 63 * (2 : ℚ) ^ 70 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkQ hpow_k (by positivity) (by positivity)) (by positivity)
      _ ≤ (2 : ℚ) ^ 36 * (2 : ℚ) ^ 70 := mul_le_mul_of_nonneg_right pow_alpha_63_mul_65_le_36 (by positivity)
      _ = (2 : ℚ) ^ 106 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 107 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P := by
    intro a b ha hb
    have hmu := inv.hmu a b ha hb
    have herr := inv.hMU_err a b ha hb
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have h4 : (4 : ℚ) * ((8 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤ 1 / 4 := by
      have hk63 : (8 : ℚ) ^ b ≤ (8 : ℚ) ^ 63 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h8 : (4 : ℚ) * (8 : ℚ) ^ 63 * 4 ≤ (2 : ℚ) ^ FP_P := by
        have h1 : (4 : ℚ) * (8 : ℚ) ^ 63 * 4 = (2 : ℚ) ^ 193 := by
          rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
          rw [← pow_add, ← pow_add]
        rw [h1]; exact pow_le_pow_right₀ (by norm_num) (by unfold FP_P; decide)
      rw [mul_div_assoc', div_le_div_iff₀ hP_pos (by norm_num : (0 : ℚ) < 4)]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk63 (by norm_num : (0 : ℚ) ≤ 4)) (by norm_num : (0 : ℚ) ≤ 4)
      linarith only [hmul, h8]
    have htri := abs_sub_abs_le_abs_sub ((MU a b : ℚ) / (2 : ℚ) ^ FP_P) (gsMuQ B a b ha (by omega))
    have h1 : |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith only [htri, hmu, herr, h4]
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
    exact_mod_cast h1
  have hD_le_550Q : ∀ j (hj : j < k), (D j : ℚ) ≤ (2 : ℚ) ^ 550 := by
    intro j hj
    obtain ⟨_, hhi, _⟩ := fp_D_pos_576 hk64 inv hj
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have h1 : (1 + 1 / (2 : ℚ) ^ 192) ≤ 2 := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ 192 := one_le_pow₀ (by norm_num)
      have hle : 1 / (2 : ℚ) ^ 192 ≤ 1 := (div_le_one (by positivity)).mpr this
      linarith only [hle]
    have h2 : (D j : ℚ) / (2 : ℚ) ^ FP_P ≤ (2 : ℚ) ^ 109 := by
      have hgs_nn : 0 ≤ gsSqQ B j hj := (bStar_props B inv.hdet j hj).2.1.le
      calc (D j : ℚ) / (2 : ℚ) ^ FP_P
          ≤ (1 + 1 / (2 : ℚ) ^ 192) * gsSqQ B j hj := hhi
        _ ≤ 2 * (2 : ℚ) ^ 108 := mul_le_mul h1 (hgs_ub j hj) hgs_nn (by norm_num)
        _ = (2 : ℚ) ^ 109 := by rw [← pow_succ']
    rw [div_le_iff₀ hP_pos] at h2
    calc (D j : ℚ) ≤ (2 : ℚ) ^ 109 * (2 : ℚ) ^ FP_P := h2
      _ = (2 : ℚ) ^ 493 := by unfold FP_P; rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 550 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hD_bnds : ∀ j < k, 0 < D j ∧ D j < (2 : Int) ^ 600 := fun j hj => by
    obtain ⟨_, _, hpos⟩ := fp_D_pos_576 hk64 inv hj
    have hlt : (D j : ℚ) < (2 : ℚ) ^ 600 :=
      (hD_le_550Q j hj).trans_lt (pow_lt_pow_right₀ (by norm_num) (by decide))
    exact ⟨hpos, by exact_mod_cast hlt⟩
  have hD_550R : ∀ j < k, (D j : ℝ) ≤ (2 : ℝ) ^ 550 := fun j hj => by
    have hR := Rat.cast_le (K := ℝ).mpr (hD_le_550Q j hj)
    simpa only [Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hR
  have hD_366 : ∀ pos, pos ≤ 37 → pos < k → (2 : Int) ^ 366 ≤ D pos := by
    intro pos hpos37 hposk
    obtain ⟨hlo, _, _⟩ := fp_D_pos_576 hk64 inv hposk
    have hlow := fp_gsSqQ_lower inv hposk
    have hpow : (339 / 250 : ℚ) ^ pos ≤ (2 : ℚ) ^ 17 :=
      (pow_le_pow_right₀ halpha1 hpos37).trans pow_alpha_37_le_17
    have hgs_nn : 0 ≤ gsSqQ B pos hposk := (bStar_props B inv.hdet pos hposk).2.1.le
    have hgs_ge : (1 : ℚ) / (2 : ℚ) ^ 17 ≤ gsSqQ B pos hposk := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := hlow.trans (mul_le_mul_of_nonneg_right hpow hgs_nn)
      linarith only [h1]
    have h1m : (1 / 2 : ℚ) ≤ 1 - 1 / (2 : ℚ) ^ 192 := by
      have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ 192 := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℚ) ^ 192 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hdiv : 1 / (2 : ℚ) ^ 192 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith only [hdiv]
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have hD_div : (1 / (2 : ℚ) ^ 18) ≤ (D pos : ℚ) / (2 : ℚ) ^ FP_P := by
      have hmul := mul_le_mul h1m hgs_ge (by positivity) (by norm_num)
      have heq : (1 / 2 : ℚ) * (1 / (2 : ℚ) ^ 17) = 1 / (2 : ℚ) ^ 18 := by norm_num
      linarith only [hlo, hmul, heq]
    rw [le_div_iff₀ hP_pos] at hD_div
    have heq2 : (1 / (2 : ℚ) ^ 18) * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 366 := by
      unfold FP_P
      rw [show (384 : Nat) = 18 + 366 by decide, pow_add]
      field_simp
    rw [heq2] at hD_div
    exact_mod_cast hD_div
  exact ⟨hgs_ub, hgs_ratio, hB_sq, hMU_abs, hD_bnds, hD_550R, hD_366⟩

private theorem finset_prod_le_prod_q_abkz {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

private theorem hadamard_lllPhi_bound_192 {k : Nat} (p : FPParams) (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 192) (hk2 : 2 ≤ k) :
    (p.d_swap_num : Int) ^ (p.e_half * 192 * (k * (k - 1) / 2)) * lllPhi (gramMat B) <
      (p.d_swap_den : Int) ^ (p.e_half * 192 * (k * (k - 1) / 2)) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 192) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ B hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ B j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 192 := by
      refine finset_prod_le_prod_q_abkz Finset.univ _ _ (fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum B hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ B j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ B j.val (by omega) ≤ rowSqQ B j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ (192 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 192) ^ m :=
      finset_prod_le_prod_q_abkz (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat B) ≤ (2 : Int) ^ (192 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 192 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (p.d_swap_num : Int) ^ p.e_half < (p.d_swap_den : Int) ^ p.e_half := by
    exact_mod_cast p.hpow_half
  have hpow_lt : ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E < ((p.d_swap_den : Int) ^ p.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E = ((2 : Int) * (p.d_swap_num : Int) ^ p.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (p.d_swap_den : Int) ^ (p.e_half * E) = ((p.d_swap_den : Int) ^ p.e_half) ^ E := by rw [← pow_mul]
  have hmul : (p.d_swap_num : Int) ^ (p.e_half * E) * lllPhi (gramMat B) ≤ (p.d_swap_num : Int) ^ (p.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  have hE_assoc : p.e_half * 192 * (k * (k - 1) / 2) = p.e_half * E := by dsimp only [E]; ring
  rw [hE_assoc, hR]; linarith

private theorem det_sq_eq_of_sameRowLat_abkz {k : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlat : SameRowLat B1 B2) (hdet2 : (Matrix.of B2).det ≠ 0) :
    (Matrix.of B1).det ^ 2 = (Matrix.of B2).det ^ 2 := by
  choose U hU using hlat.2
  choose V hV using hlat.1
  have hMU : Matrix.of B1 = Matrix.of U * Matrix.of B2 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hU i j
  have hMV : Matrix.of B2 = Matrix.of V * Matrix.of B1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hV i j
  have hdU : (Matrix.of B1).det = (Matrix.of U).det * (Matrix.of B2).det := by rw [hMU, Matrix.det_mul]
  have hdV : (Matrix.of B2).det = (Matrix.of V).det * (Matrix.of B1).det := by rw [hMV, Matrix.det_mul]
  have huv : (Matrix.of V).det * (Matrix.of U).det = 1 := mul_right_cancel₀ hdet2 (by
    calc (Matrix.of V).det * (Matrix.of U).det * (Matrix.of B2).det
        = (Matrix.of V).det * ((Matrix.of U).det * (Matrix.of B2).det) := mul_assoc _ _ _
      _ = (Matrix.of V).det * (Matrix.of B1).det := by rw [← hdU]
      _ = (Matrix.of B2).det := hdV.symm
      _ = 1 * (Matrix.of B2).det := (one_mul _).symm)
  have hu_sq : (Matrix.of U).det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huv with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  rw [hdU, mul_pow, hu_sq, one_mul]

private theorem bD_gram_full_eq_abkz {k : Nat} (B : Fin k → Fin k → Int) :
    bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
  rw [bD_self]
  have hgram : gramMat B = Matrix.of B * (Matrix.of B).transpose := by
    ext i j; simp [gramMat, Matrix.mul_apply]
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Log-determinant profile `S(j) = (1/2) * log (bD (gramMat B) j)`. -/
private noncomputable def logProf44 {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) : ℝ :=
  (1 / 2 : ℝ) * Real.log (bD (gramMat B) j : ℝ)

/-- Per-block-size Blichfeldt log-constant `Clog44 m = log ((1005/1000) * (blichNum44 m / 10000))`. -/
private noncomputable def bkz44Clog (m : Nat) : ℝ :=
  Real.log ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000))

private theorem logProf44_zero {k : Nat} (B : Fin k → Fin k → Int) : logProf44 B 0 = 0 := by
  simp [logProf44, bD_zero]

private theorem logProf44_full {k : Nat} {B B0 : Fin k → Fin k → Int}
    (hlat : SameRowLat B B0) (hdet0 : (Matrix.of B0).det ≠ 0) :
    logProf44 B k = logProf44 B0 k := by
  unfold logProf44
  rw [bD_gram_full_eq_abkz B, bD_gram_full_eq_abkz B0, det_sq_eq_of_sameRowLat_abkz hlat hdet0]

private theorem prod_gsSqQ_block_eq44 {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {pos m : Nat} (hstop : pos + m ≤ k) :
    (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) =
      (bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ) := by
  have hb0 : (0 : ℝ) < (bD (gramMat B) pos : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  rw [eq_div_iff hb0.ne']
  have hq0 := bD_eq_prod_gsSqQ B hdet (show pos ≤ k by omega)
  have hqm := bD_eq_prod_gsSqQ B hdet hstop
  have hR0 : (bD (gramMat B) pos : ℝ) = ∏ j : Fin pos, (gsSqQ B j.val (by omega) : ℝ) := by
    simpa using congrArg (Rat.cast (K := ℝ)) hq0
  have hRm : (bD (gramMat B) (pos + m) : ℝ) = ∏ j : Fin (pos + m), (gsSqQ B j.val (by omega) : ℝ) := by
    simpa using congrArg (Rat.cast (K := ℝ)) hqm
  rw [hR0, hRm, mul_comm]
  let f : Nat → ℝ := fun a => if h : a < k then (gsSqQ B a h : ℝ) else 1
  have h1 : (∏ j : Fin pos, (gsSqQ B j.val (by omega) : ℝ)) = ∏ a ∈ Finset.range pos, f a := by
    rw [← Fin.prod_univ_eq_prod_range f pos]
    exact Finset.prod_congr rfl fun j _ => by simp [f, show j.val < k by omega]
  have h2 : (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) = ∏ u ∈ Finset.range m, f (pos + u) := by
    rw [← Fin.prod_univ_eq_prod_range (fun u => f (pos + u)) m]
    exact Finset.prod_congr rfl fun u _ => by simp [f, show pos + u.val < k by omega]
  have h3 : (∏ j : Fin (pos + m), (gsSqQ B j.val (by omega) : ℝ)) = ∏ a ∈ Finset.range (pos + m), f a := by
    rw [← Fin.prod_univ_eq_prod_range f (pos + m)]
    exact Finset.prod_congr rfl fun j _ => by simp [f, show j.val < k by omega]
  rw [h1, h2, h3, Finset.prod_range_add]

private theorem logProf44_step_of_bD_bound {k : Nat} (B Bf : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hdetf : (Matrix.of Bf).det ≠ 0)
    {pos m : Nat} (hm2 : 2 ≤ m) (hm44 : m ≤ 44) (hstop : pos + m ≤ k)
    (hbD : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
      ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) *
        (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))) :
    logProf44 Bf (pos + 1) ≤
      ((m : ℝ) - 1) / (m : ℝ) * logProf44 B pos + (1 : ℝ) / (m : ℝ) * logProf44 B (pos + m) +
        bkz44Clog m / 2 := by
  have hbDf_pos : (0 : ℝ) < (bD (gramMat Bf) (pos + 1) : ℝ) := by exact_mod_cast bD_gram_pos Bf hdetf (by omega)
  have hbD0_pos : (0 : ℝ) < (bD (gramMat B) pos : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hbDm_pos : (0 : ℝ) < (bD (gramMat B) (pos + m) : ℝ) := by exact_mod_cast bD_gram_pos B hdet hstop
  have hnum_pos : (0 : ℝ) < (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) := by
    interval_cases m <;> norm_num [blichNum44]
  have hprod := prod_gsSqQ_block_eq44 B hdet hstop
  have hdiv_pos : (0 : ℝ) < (bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ) := div_pos hbDm_pos hbD0_pos
  rw [hprod] at hbD
  have hlog := Real.log_le_log hbDf_pos hbD
  have hrpow_pos : (0 : ℝ) < ((bD (gramMat B) (pos + m) : ℝ) / (bD (gramMat B) pos : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_pos_of_pos hdiv_pos _
  rw [Real.log_mul hbD0_pos.ne' (mul_pos hnum_pos hrpow_pos).ne',
      Real.log_mul hnum_pos.ne' hrpow_pos.ne',
      Real.log_rpow hdiv_pos,
      Real.log_div hbDm_pos.ne' hbD0_pos.ne'] at hlog
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold logProf44 bkz44Clog
  have halg : (1 / 2 : ℝ) * (Real.log (bD (gramMat B) pos : ℝ) +
      (Real.log ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000)) +
        (1 : ℝ) / (m : ℝ) * (Real.log (bD (gramMat B) (pos + m) : ℝ) - Real.log (bD (gramMat B) pos : ℝ)))) =
      ((m : ℝ) - 1) / (m : ℝ) * ((1 / 2 : ℝ) * Real.log (bD (gramMat B) pos : ℝ)) +
      (1 : ℝ) / (m : ℝ) * ((1 / 2 : ℝ) * Real.log (bD (gramMat B) (pos + m) : ℝ)) +
      Real.log ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000)) / 2 := by
    field_simp [hm_ne]; ring
  linarith

/-- Helper: `Real.log a ≤ b` whenever `0 < a`, `0 ≤ b`, and `a ≤ ∑_{i < 6} b^i / i!`. -/
private theorem log_le_of_sum_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ 1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24 + b ^ 5 / 120) :
    Real.log a ≤ b := by
  rw [Real.log_le_iff_le_exp ha]
  have hsum := Real.sum_le_exp_of_nonneg hb 6
  have heq : ∑ i ∈ Finset.range 6, b ^ i / (Nat.factorial i : ℝ) =
      1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24 + b ^ 5 / 120 := by
    rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Nat.factorial]
    ring
  linarith [hsum, heq]

/-- `Real.log (339 / 250) / 4 ≤ 7615 / 100000 = 442/20000 + 5405/100000`. -/
private theorem log_alpha_lll_le44 :
    Real.log (339 / 250 : ℝ) / 4 ≤ (442 / 10000 : ℝ) / 2 + 541 / 10000 := by
  have h1 : Real.log (339 / 250 : ℝ) ≤ 3048 / 10000 :=
    log_le_of_sum_le (by norm_num) (by norm_num) (by norm_num)
  linarith

private theorem bkz44Clog_44_le : bkz44Clog 44 ≤ (43 : ℝ) * (442 / 10000 : ℝ) := by
  unfold bkz44Clog
  have hbn : (blichNum44 44 : ℝ) = 66473 := by
    have : blichNum44 44 = 66473 := by decide
    exact_mod_cast this
  rw [hbn]
  -- exp(1.9006) > 6.6805365; check via (exp(1.9006 / 2))^2
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hhalf : (2585 / 1000 : ℝ) ≤ Real.exp (9503 / 10000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9503 / 10000) 6
    have heq : ∑ i ∈ Finset.range 6, (9503 / 10000 : ℝ) ^ i / (Nat.factorial i : ℝ) =
        1 + (9503 / 10000 : ℝ) + (9503 / 10000 : ℝ) ^ 2 / 2 + (9503 / 10000 : ℝ) ^ 3 / 6 +
        (9503 / 10000 : ℝ) ^ 4 / 24 + (9503 / 10000 : ℝ) ^ 5 / 120 := by
      rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
        Nat.factorial]; ring
    linarith [hsum, heq, show (2585 / 1000 : ℝ) ≤ 1 + (9503 / 10000 : ℝ) + (9503 / 10000 : ℝ) ^ 2 / 2 +
      (9503 / 10000 : ℝ) ^ 3 / 6 + (9503 / 10000 : ℝ) ^ 4 / 24 + (9503 / 10000 : ℝ) ^ 5 / 120 by norm_num]
  have hsq := pow_le_pow_left₀ (by norm_num) hhalf 2
  rw [← Real.exp_nat_mul] at hsq
  have harg : (2 : ℕ) * (9503 / 10000 : ℝ) = (43 : ℝ) * (442 / 10000 : ℝ) := by norm_num
  rw [harg] at hsq
  linarith [hsq, show (1005 / 1000 : ℝ) * (66473 / 10000 : ℝ) ≤ (2585 / 1000 : ℝ) ^ 2 by norm_num]

private theorem bkz44Clog_tail_le {m : Nat} (hm2 : 2 ≤ m) (hm44 : m < 44) :
    bkz44Clog m ≤ ((m : ℝ) - 1) * (442 / 10000 : ℝ) + 2 * (504 / 100 : ℝ) / (m : ℝ) := by
  unfold bkz44Clog
  have hbn_pos : (0 : ℝ) < (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) := by
    interval_cases m <;> norm_num [blichNum44]
  rw [Real.log_le_iff_le_exp hbn_pos]
  -- For every 2 ≤ m < 44, (1005/1000)*(blichNum44 m / 10000) ≤ (∑_{i<6} (rhs/2)^i / i!)^2 ≤ exp(rhs)
  set rhs : ℝ := ((m : ℝ) - 1) * (442 / 10000 : ℝ) + 2 * (504 / 100 : ℝ) / (m : ℝ)
  have hrhs_nn : 0 ≤ rhs / 2 := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
    dsimp only [rhs]; positivity
  have hhalf := Real.sum_le_exp_of_nonneg hrhs_nn 6
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range 6, (rhs / 2) ^ i / (Nat.factorial i : ℝ) :=
    Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg hrhs_nn i) (Nat.cast_nonneg _)
  have hsq := pow_le_pow_left₀ hsum_nn hhalf 2
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (rhs / 2) = rhs by push_cast; ring] at hsq
  refine le_trans ?_ hsq
  have heq : ∑ i ∈ Finset.range 6, (rhs / 2) ^ i / (Nat.factorial i : ℝ) =
      1 + (rhs / 2) + (rhs / 2) ^ 2 / 2 + (rhs / 2) ^ 3 / 6 + (rhs / 2) ^ 4 / 24 + (rhs / 2) ^ 5 / 120 := by
    rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Nat.factorial]; ring
  rw [heq]; dsimp only [rhs]
  interval_cases m <;> norm_num [blichNum44]

/-- Initial LLL profile bound for `44 ≤ k`:
`logProf44 B j ≤ (j/k) * logProf44 B k + (442/10000) * gsWeight k j / 2 + tailOffset k 44 (504/100) j + (541/10000) * gsWeight k j`. -/
private theorem initial_lll_profile_bound44 {k : Nat} (hk44 : 44 ≤ k)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    ∀ j, j ≤ k →
      logProf44 B j ≤ (j : ℝ) / (k : ℝ) * logProf44 B k +
        (442 / 10000 : ℝ) * gsWeight k j / 2 +
        tailOffset k 44 (504 / 100) j +
        (541 / 10000 : ℝ) * gsWeight k j := by
  intro j hj
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let g : Nat → ℝ := fun a => if h : a < k then Real.log (gsSqQ B a h : ℝ) else 0
  have hlog_bD : ∀ m (hm : m ≤ k), Real.log (bD (gramMat B) m : ℝ) = ∑ a ∈ Finset.range m, g a := by
    intro m hm
    have hq := bD_eq_prod_gsSqQ B inv.hdet hm
    have hR : (bD (gramMat B) m : ℝ) = ∏ a ∈ Finset.range m, if h : a < k then (gsSqQ B a h : ℝ) else 1 := by
      have h1 : (bD (gramMat B) m : ℝ) = ∏ i : Fin m, (gsSqQ B i.val (by omega) : ℝ) := by
        simpa using congrArg (Rat.cast (K := ℝ)) hq
      rw [h1, ← Fin.prod_univ_eq_prod_range (fun a => if h : a < k then (gsSqQ B a h : ℝ) else 1) m]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : i.val < k := by omega
      simp [hi]
    rw [hR, Real.log_prod (fun a ha => by
      have ha' : a < k := by have := Finset.mem_range.mp ha; omega
      simp only [ha', ↓reduceDIte]
      have hpos : (0 : ℚ) < gsSqQ B a ha' := (bStar_props B inv.hdet a ha').2.1
      exact (Rat.cast_pos (K := ℝ).mpr hpos).ne')]
    exact Finset.sum_congr rfl fun a ha => by
      have ha' : a < k := by have := Finset.mem_range.mp ha; omega
      simp [g, ha']
  have hpair : ∀ a b, a < j → j ≤ b → b < k →
      g a - g b ≤ ((b : ℝ) - (a : ℝ)) * Real.log (339 / 250 : ℝ) := by
    intro a b ha hjb hbk
    have hak : a < k := by omega
    simp only [g, hak, hbk, ↓reduceDIte]
    have hrat := fp_gsSqQ_ratio inv (show a ≤ b by omega) hbk
    have hratR : (gsSqQ B a hak : ℝ) ≤ (339 / 250 : ℝ) ^ (b - a) * (gsSqQ B b hbk : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hrat
      push_cast at h; exact h
    have hga_pos : (0 : ℝ) < (gsSqQ B a hak : ℝ) := by exact_mod_cast (bStar_props B inv.hdet a hak).2.1
    have hgb_pos : (0 : ℝ) < (gsSqQ B b hbk : ℝ) := by exact_mod_cast (bStar_props B inv.hdet b hbk).2.1
    have hlog := Real.log_le_log hga_pos hratR
    rw [Real.log_mul (by positivity) hgb_pos.ne', Real.log_pow, Nat.cast_sub (by omega)] at hlog
    linarith
  have hdiff_eq : (k : ℝ) * (∑ a ∈ Finset.range j, g a) - (j : ℝ) * (∑ a ∈ Finset.range k, g a) =
      ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b) := by
    have hsplit : ∑ a ∈ Finset.range k, g a = (∑ a ∈ Finset.range j, g a) + (∑ b ∈ Finset.Ico j k, g b) := by
      have h := Finset.sum_Ico_consecutive g (Nat.zero_le j) hj
      simpa [Nat.Ico_zero_eq_range] using h.symm
    rw [hsplit]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul]
    rw [← Finset.mul_sum, Nat.cast_sub hj]; ring
  have hsum_ba : ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ)) =
      (k : ℝ) * gsWeight k j / 2 := by
    have hsum_nat : ∀ n : Nat, (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    have hsum_ico : ∑ b ∈ Finset.Ico j k, (b : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 - (j : ℝ) * ((j : ℝ) - 1) / 2 := by
      have h := Finset.sum_Ico_consecutive (fun i : Nat => (i : ℝ)) (Nat.zero_le j) hj
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, hsum_nat k, hsum_nat j] at h
      linarith
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, hsum_ico]
    rw [← Finset.mul_sum, hsum_nat j, Nat.cast_sub hj]
    unfold gsWeight; ring
  have hsum_le : ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b) ≤
      ((k : ℝ) * gsWeight k j / 2) * Real.log (339 / 250 : ℝ) := by
    calc ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, (g a - g b)
        ≤ ∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ)) * Real.log (339 / 250 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact hpair a b (Finset.mem_range.mp ha) (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2
      _ = (∑ a ∈ Finset.range j, ∑ b ∈ Finset.Ico j k, ((b : ℝ) - (a : ℝ))) * Real.log (339 / 250 : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ = ((k : ℝ) * gsWeight k j / 2) * Real.log (339 / 250 : ℝ) := by rw [hsum_ba]
  have hmain : logProf44 B j - (j : ℝ) / (k : ℝ) * logProf44 B k ≤
      (Real.log (339 / 250 : ℝ) / 4) * gsWeight k j := by
    unfold logProf44
    rw [hlog_bD j hj, hlog_bD k le_rfl]
    have hmul : (2 * (k : ℝ)) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range j, g a) -
        (j : ℝ) / (k : ℝ) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range k, g a))) ≤
        (2 * (k : ℝ)) * ((Real.log (339 / 250 : ℝ) / 4) * gsWeight k j) := by
      have hL : (2 * (k : ℝ)) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range j, g a) -
          (j : ℝ) / (k : ℝ) * ((1 / 2 : ℝ) * (∑ a ∈ Finset.range k, g a))) =
          (k : ℝ) * (∑ a ∈ Finset.range j, g a) - (j : ℝ) * (∑ a ∈ Finset.range k, g a) := by
        field_simp [hk_pos.ne']
      have hR : (2 * (k : ℝ)) * ((Real.log (339 / 250 : ℝ) / 4) * gsWeight k j) =
          ((k : ℝ) * gsWeight k j / 2) * Real.log (339 / 250 : ℝ) := by ring
      rw [hL, hR, hdiff_eq]; exact hsum_le
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hw_nn : 0 ≤ gsWeight k j := by
    unfold gsWeight
    have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    exact mul_nonneg (Nat.cast_nonneg j) (by linarith)
  have hslope := mul_le_mul_of_nonneg_right log_alpha_lll_le44 hw_nn
  have htail := tailOffset_nonneg k 44 (by norm_num : (0 : ℝ) ≤ 504 / 100) j
  linarith

/-- 1-step Prefix AEPS bound for `2 ≤ k ≤ 53` (`m = min 44 k`):
`(∏_{u < m} gsSqQ B u)^{1/m} ≤ (339/250)^{(k - m)/2} * |det B0|^{2/k}`! -/
private theorem prefix_aeps44_gm_le {k : Nat} (hk2 : 2 ≤ k) (hk53 : k ≤ 53)
    {B B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hsame : SameRowLat B B0)
    (inv : FPCholeskyInv B MU D k FP_P (339 / 250)) :
    let m := min 44 k
    (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) *
      (∏ u : Fin m, (gsSqQ B u.val (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  intro m
  have hm2 : 2 ≤ m := by omega
  have hm44 : m ≤ 44 := by omega
  have hmk : m ≤ k := by omega
  have hdet_pos : (0 : ℝ) < (|(Matrix.of B0).det| : ℝ) := by
    have : (0 : Int) < |(Matrix.of B0).det| := abs_pos.mpr hdet0
    exact_mod_cast this
  have hgs_pos : ∀ r (hr : r < k), (0 : ℝ) < (gsSqQ B r hr : ℝ) := fun r hr => by
    exact_mod_cast (bStar_props B inv.hdet r hr).2.1
  set Pm : ℝ := ∏ u : Fin m, (gsSqQ B u.val (by omega) : ℝ)
  set Ps : ℝ := ∏ t : Fin (k - m), (gsSqQ B (m + t.val) (by omega) : ℝ)
  have hPm_pos : 0 < Pm := Finset.prod_pos fun u _ => hgs_pos _ _
  have hPs_pos : 0 < Ps := Finset.prod_pos fun t _ => hgs_pos _ _
  have hsplit_full : Pm * Ps = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
    have hq := bD_eq_prod_gsSqQ B inv.hdet le_rfl
    have hfull : (bD (gramMat B) k : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
      rw [bD_gram_full_eq_abkz B, det_sq_eq_of_sameRowLat_abkz hsame hdet0]
      push_cast; rw [sq_abs]
    rw [← hfull]
    have hR : (bD (gramMat B) k : ℝ) = ∏ j : Fin k, (gsSqQ B j.val j.isLt : ℝ) := by
      simpa using congrArg (Rat.cast (K := ℝ)) hq
    rw [hR]
    let f : Nat → ℝ := fun a => if h : a < k then (gsSqQ B a h : ℝ) else 1
    have h1 : (∏ j : Fin k, (gsSqQ B j.val j.isLt : ℝ)) = ∏ a ∈ Finset.range k, f a := by
      rw [← Fin.prod_univ_eq_prod_range f k]
      exact Finset.prod_congr rfl fun j _ => by simp [f, j.isLt]
    have h2 : ∏ a ∈ Finset.range k, f a = (∏ a ∈ Finset.range m, f a) * (∏ t ∈ Finset.range (k - m), f (m + t)) := by
      conv_lhs => rw [show k = m + (k - m) by omega]
      exact Finset.prod_range_add f m (k - m)
    rw [h1, h2]; congr 1
    · rw [← Fin.prod_univ_eq_prod_range f m]
      exact Finset.prod_congr rfl fun u _ => by simp [f, show u.val < k by omega]
    · rw [← Fin.prod_univ_eq_prod_range (fun t => f (m + t)) (k - m)]
      exact Finset.prod_congr rfl fun t _ => by simp [f, show m + t.val < k by omega]
  have hpair : Pm ^ (k - m) ≤
      (339 / 250 : ℝ) ^ (∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) * Ps ^ m := by
    have h1 : ∀ u : Fin m, ∀ t : Fin (k - m),
        (gsSqQ B u.val (by omega) : ℝ) ≤
          (339 / 250 : ℝ) ^ (m + t.val - u.val) * (gsSqQ B (m + t.val) (by omega) : ℝ) := by
      intro u t
      have hq := fp_gsSqQ_ratio inv (show u.val ≤ m + t.val by omega) (show m + t.val < k by omega)
      have hR := Rat.cast_le (K := ℝ).mpr hq; push_cast at hR; exact hR
    have hprod_aux : ∀ {α : Type} [DecidableEq α] (s : Finset α) {f g : α → ℝ},
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
      intro α _ s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    have hprod_all :
        ∏ u : Fin m, ∏ t : Fin (k - m), (gsSqQ B u.val (by omega) : ℝ) ≤
        ∏ u : Fin m, ∏ t : Fin (k - m),
          ((339 / 250 : ℝ) ^ (m + t.val - u.val) * (gsSqQ B (m + t.val) (by omega) : ℝ)) :=
      hprod_aux Finset.univ (fun _ _ => Finset.prod_nonneg fun _ _ => (hgs_pos _ _).le) fun u _ =>
        hprod_aux Finset.univ (fun _ _ => (hgs_pos _ _).le) fun t _ => h1 u t
    have hlhs : ∏ u : Fin m, ∏ _t : Fin (k - m), (gsSqQ B u.val (by omega) : ℝ) = Pm ^ (k - m) := by
      simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [← Finset.prod_pow]
    have hrhs : ∏ u : Fin m, ∏ t : Fin (k - m),
          ((339 / 250 : ℝ) ^ (m + t.val - u.val) * (gsSqQ B (m + t.val) (by omega) : ℝ)) =
        (339 / 250 : ℝ) ^ (∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) * Ps ^ m := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hlhs, ← hrhs]; exact hprod_all
  have hsum_exact : 2 * ∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val) = m * (k - m) * k := by
    have h1 : ∀ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val) =
        (k - m) * (m - u.val) + (k - m) * (k - m - 1) / 2 := by
      intro u
      have hrew : ∀ t : Fin (k - m), m + t.val - u.val = (m - u.val) + t.val := fun t => by omega
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i => i) (k - m), Finset.sum_range_id]
    have h2 : ∑ u : Fin m, (m - u.val) = m * (m + 1) / 2 := by
      have htot : 2 * ∑ u : Fin m, (m - u.val) = m * (m + 1) := by
        have hsum_id : ∑ u : Fin m, u.val = m * (m - 1) / 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id]
        have hadd : (∑ u : Fin m, (m - u.val)) + (∑ u : Fin m, u.val) = m * m := by
          rw [← Finset.sum_add_distrib]
          have : ∀ u : Fin m, m - u.val + u.val = m := fun u => by omega
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hev : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
        obtain ⟨q, hq⟩ := hev
        rw [hq, Nat.mul_div_right _ (by decide)] at hsum_id
        have hrel : m * (m + 1) + m * (m - 1) = 2 * (m * m) := by
          cases m with
          | zero => simp
          | succ m' => simp only [Nat.add_sub_cancel]; ring
        omega
      omega
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hev1 : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    have hev2 : 2 ∣ (k - m) * (k - m - 1) := Nat.even_mul_pred_self (k - m) |>.two_dvd
    obtain ⟨q1, hq1⟩ := hev1; obtain ⟨q2, hq2⟩ := hev2
    rw [hq1, hq2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    by_cases hkm : m = k
    · have h0 : k - m = 0 := by omega
      rw [h0] at hq2 ⊢; simp at hq2 ⊢; omega
    · have hkm1 : 1 ≤ k - m := by omega
      zify [hmk, hkm1] at hq1 hq2 ⊢; nlinarith
  have hsum_le : ∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val) ≤ 9 * (m * k) / 2 := by
    have hkm : k - m ≤ 9 := by dsimp [m]; omega
    have hmul : m * (k - m) * k ≤ 9 * (m * k) := by
      rw [show 9 * (m * k) = m * 9 * k by ring]
      exact Nat.mul_le_mul_right k (Nat.mul_le_mul_left m hkm)
    omega
  have hsum_le2 : 2 * ∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val) ≤ 9 * (m * k) := by omega
  have hpow_le : (Pm ^ k) ^ 2 ≤ ((339 / 250 : ℝ) ^ (9 * (m * k))) * (((|(Matrix.of B0).det| : ℝ) ^ 2) ^ m) ^ 2 := by
    have h1 : Pm ^ k = Pm ^ m * Pm ^ (k - m) := by rw [← pow_add, show m + (k - m) = k by omega]
    have h2 : ((|(Matrix.of B0).det| : ℝ) ^ 2) ^ m = Pm ^ m * Ps ^ m := by rw [← hsplit_full, mul_pow]
    have hpair2 := pow_le_pow_left₀ (by positivity) hpair 2
    rw [mul_pow] at hpair2
    conv at hpair2 => rhs; lhs; rw [← pow_mul]
    have halpha_le : (339 / 250 : ℝ) ^ ((∑ u : Fin m, ∑ t : Fin (k - m), (m + t.val - u.val)) * 2) ≤
        (339 / 250 : ℝ) ^ (9 * (m * k)) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h1, h2, mul_pow, mul_pow]
    calc (Pm ^ m) ^ 2 * (Pm ^ (k - m)) ^ 2
        ≤ (Pm ^ m) ^ 2 * ((339 / 250 : ℝ) ^ (9 * (m * k)) * (Ps ^ m) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpair2.trans (mul_le_mul_of_nonneg_right halpha_le (by positivity))) (by positivity)
      _ = (339 / 250 : ℝ) ^ (9 * (m * k)) * ((Pm ^ m) ^ 2 * (Ps ^ m) ^ 2) := by ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have htake := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) * (k : ℝ)))
  have hlhs_rpow : ((Pm ^ k) ^ 2) ^ ((1 : ℝ) / (2 * (m : ℝ) * (k : ℝ))) = Pm ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hPm_pos.le]
    congr 1; push_cast; field_simp [hm_pos.ne', hk_pos.ne']
  have hrhs_rpow :
      ((339 / 250 : ℝ) ^ (9 * (m * k)) * (((|(Matrix.of B0).det| : ℝ) ^ 2) ^ m) ^ 2) ^ ((1 : ℝ) / (2 * (m : ℝ) * (k : ℝ))) =
      ((339 / 250 : ℝ) ^ (9 : Nat)) ^ ((1 : ℝ) / 2) * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · rw [← Real.rpow_natCast (339 / 250 : ℝ) (9 * (m * k)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (339 / 250 : ℝ) 9, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; field_simp [hm_pos.ne', hk_pos.ne']
    · rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
      congr 1; push_cast; field_simp [hm_pos.ne', hk_pos.ne']
  rw [hlhs_rpow, hrhs_rpow] at htake
  have hcoef : (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * ((339 / 250 : ℝ) ^ (9 : Nat)) ^ ((1 : ℝ) / 2) ≤ (103 / 20 : ℝ) ^ 2 := by
    have hbn_le : (blichNum44 m : ℝ) / 10000 ≤ 66473 / 10000 := by
      have hnat : blichNum44 m ≤ 66473 := by
        dsimp only [m]
        have : min 44 k ≤ 44 := Nat.min_le_left 44 k
        generalize min 44 k = m0 at *
        interval_cases m0 <;> decide
      have hR : (blichNum44 m : ℝ) ≤ 66473 := by exact_mod_cast hnat
      linarith
    have hpow9 : ((339 / 250 : ℝ) ^ (9 : Nat)) ^ ((1 : ℝ) / 2) ≤ 396 / 100 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hbn_le (by norm_num : (0 : ℝ) ≤ 1005 / 1000)) hpow9
      (Real.rpow_nonneg (by positivity) _) (by norm_num)
    linarith [h1, show (1005 / 1000 : ℝ) * (66473 / 10000 : ℝ) * (396 / 100 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 by norm_num]
  calc (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * Pm ^ ((1 : ℝ) / (m : ℝ))
      ≤ (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) *
          (((339 / 250 : ℝ) ^ (9 : Nat)) ^ ((1 : ℝ) / 2) * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left htake (by positivity)
    _ = ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * ((339 / 250 : ℝ) ^ (9 : Nat)) ^ ((1 : ℝ) / 2)) *
          (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by ring
    _ ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Final BKZ-44 gamma bound for `54 ≤ k ≤ 64` after `12` Gauss–Seidel tours. -/
private theorem bkz44_12tours_gamma_le {k : Nat} (hk54 : 54 ≤ k) (hk64 : k ≤ 64)
    {Bf B0 : Fin k → Fin k → Int} (hdet0 : (Matrix.of B0).det ≠ 0)
    (hdetf : (Matrix.of Bf).det ≠ 0) (hsame : SameRowLat Bf B0)
    (hprof : logProf44 Bf 1 ≤ (1 : ℝ) / (k : ℝ) * logProf44 B0 k +
      (442 / 10000 : ℝ) * gsWeight k 1 / 2 + tailOffset k 44 (504 / 100) 1 +
      (36 / 100 : ℝ) ^ 12 * (541 / 10000 : ℝ) * gsWeight k 1) :
    (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdet_pos : (0 : ℝ) < (|(Matrix.of B0).det| : ℝ) := by
    have : (0 : Int) < |(Matrix.of B0).det| := abs_pos.mpr hdet0
    exact_mod_cast this
  have hlogB0k : logProf44 B0 k = Real.log (|(Matrix.of B0).det| : ℝ) := by
    unfold logProf44
    rw [bD_gram_full_eq_abkz B0]
    have hcast : (((Matrix.of B0).det ^ 2 : Int) : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
      push_cast; rw [sq_abs]
    rw [hcast, Real.log_pow]; ring
  have hgs1 : gsWeight k 1 = (k : ℝ) - 1 := by unfold gsWeight; ring
  have htail1 : tailOffset k 44 (504 / 100) 1 = (504 / 100 : ℝ) / ((k - 43 : Nat) : ℝ) := by
    unfold tailOffset
    rw [if_neg (by omega), if_pos (by omega)]
    have heq : k - 44 + 1 = k - 43 := by omega
    rw [heq]; ring
  have hconst_le : (442 / 10000 : ℝ) * ((k : ℝ) - 1) / 2 + (504 / 100 : ℝ) / ((k - 43 : Nat) : ℝ) +
      (36 / 100 : ℝ) ^ 12 * (541 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 1633 / 1000 := by
    have hrem : (36 / 100 : ℝ) ^ 12 * (541 / 10000 : ℝ) * ((k : ℝ) - 1) ≤ 1 / 10000 := by
      have hk_le : (k : ℝ) - 1 ≤ 63 := by
        have : (k : ℝ) ≤ 64 := by exact_mod_cast hk64
        linarith
      have h36 : (36 / 100 : ℝ) ^ 12 * (541 / 10000 : ℝ) * 63 ≤ 1 / 10000 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℝ) ≤ (36 / 100 : ℝ) ^ 12 * (541 / 10000 : ℝ))
      linarith
    have hmain : (442 / 10000 : ℝ) * ((k : ℝ) - 1) / 2 + (504 / 100 : ℝ) / ((k - 43 : Nat) : ℝ) ≤ 16329 / 10000 := by
      interval_cases k <;> norm_num
    linarith
  have hlog1 : logProf44 Bf 1 ≤ (1 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) + 1633 / 1000 := by
    rw [hlogB0k, hgs1, htail1] at hprof; linarith
  have hbD1_pos : (0 : ℝ) < (bD (gramMat Bf) 1 : ℝ) := by exact_mod_cast bD_gram_pos Bf hdetf (by omega)
  have h2log : Real.log (bD (gramMat Bf) 1 : ℝ) ≤
      (2 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) + 3266 / 1000 := by
    unfold logProf44 at hlog1
    have hmul : 2 * ((1 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ)) =
        (2 : ℝ) / (k : ℝ) * Real.log (|(Matrix.of B0).det| : ℝ) := by ring
    linarith
  have hexp_le := Real.exp_le_exp.mpr h2log
  rw [Real.exp_log hbD1_pos, Real.exp_add, mul_comm ((2 : ℝ) / (k : ℝ)), ← Real.rpow_def_of_pos hdet_pos] at hexp_le
  have hexp3266 : Real.exp (3266 / 1000 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 := by
    have hstep : Real.exp (3266 / 4000 : ℝ) ≤ 2263 / 1000 := by
      have h := Real.exp_bound (x := (3266 / 4000 : ℝ)) (n := 6) (by norm_num) (by decide)
      rw [abs_le] at h
      have hsum : (∑ m ∈ Finset.range 6, (3266 / 4000 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
          |(3266 / 4000 : ℝ)| ^ 6 * ((6 + 1 : Nat) / ((6 : Nat).factorial * 6 : ℝ)) ≤ 2263 / 1000 := by
        rw [show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
          Nat.factorial]; norm_num
      linarith [h.2]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
    rw [← Real.exp_nat_mul] at hpow
    have harg : (4 : ℕ) * (3266 / 4000 : ℝ) = 3266 / 1000 := by norm_num
    rw [harg] at hpow
    linarith [hpow, show (2263 / 1000 : ℝ) ^ 4 ≤ (103 / 20 : ℝ) ^ 2 by norm_num]
  have hmul := mul_le_mul_of_nonneg_left hexp3266 (Real.rpow_nonneg hdet_pos.le ((2 : ℝ) / (k : ℝ)))
  linarith [hexp_le, hmul]

-- =====================================================================
-- 3. Cycle-Bound Constants & Memory Disjointness Helpers
-- =====================================================================

def AS18_BKZ_TOURS : Nat := 12

def maxSwaps192 (k : Nat) : Nat := 77 * 192 * (k * (k - 1) / 2)

def cyAS18PosStep (k : Nat) : Nat :=
  max (cyAS18Oracle 44) 272000000000000000000000000000 + cyInsert k 44 + cyFPLLL k (2 * maxSwaps192 k + k) + 200

def cyAS18Tour (k : Nat) : Nat := (k - 1) * cyAS18PosStep k + 100

def cyAS18BkzRun (k : Nat) : Nat :=
  cyFPLLL k (2 * maxSwaps192 k + k) + AS18_BKZ_TOURS * cyAS18Tour k + 200

def cyAS18BkzMain (k inL outL : Nat) : Nat :=
  (44 + (6 * FP_L_W + 7) + k * (15 + k * (30 + (7 + 9 * max inL FP_L_B)))) + 2 +
  cyAS18BkzRun k + (8 + k * (20 + (7 + 9 * max FP_L_B outL)))

/-- Addresses modified by `as18_bkz_run`: disjoint from `sb + 104` (`outL`) and `sb + 120` (`outBase`). -/
def AS18BkzMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120

private theorem not_isSReg_x1 : ¬ IsSReg .x1 := by simp [IsSReg]
private theorem not_isSReg_x5 : ¬ IsSReg .x5 := by simp [IsSReg]
private theorem not_isSReg_x6 : ¬ IsSReg .x6 := by simp [IsSReg]
private theorem not_isSReg_x7 : ¬ IsSReg .x7 := by simp [IsSReg]
private theorem not_isSReg_x10 : ¬ IsSReg .x10 := by simp [IsSReg]
private theorem not_isSReg_x11 : ¬ IsSReg .x11 := by simp [IsSReg]

private theorem fpRegs_of_ne_ab {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State} {rd : Reg}
    (h : ∀ r, r ≠ rd → s'.getReg r = s.getReg r) (hns : ¬ IsSReg rd) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r (fun heq => hns (heq ▸ hrs))) hr

private theorem fpRegs_of_get_base_ab {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hrs => h r
    (fun heq => by rw [heq] at hrs; simp [IsSReg] at hrs)
    (fun heq => by rw [heq] at hrs; simp [IsSReg] at hrs)
    (fun heq => by rw [heq] at hrs; simp [IsSReg] at hrs)) hr

private theorem bv64_slt_true_ab {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  have ha : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [BitVec.slt, ha, hb', decide_eq_true_eq]; exact_mod_cast hlt

private theorem bv64_slt_false_ab {a b : Nat} (hge : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [BitVec.slt, ha', hb', decide_eq_false_iff_not]; omega

private theorem sb_le_bkz_ab {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) : bl.lay.sb + 256 ≤ bl.bkzBase := by
  unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
    FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega

private theorem fplllMod_lt_bkz_ab {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {a : Nat} (h : FPLLLMod bl.lay a) : a < bl.bkzBase :=
  (bl.fplllMod_lt_bkzBase h).2

private theorem enumMod_lt_as18_ab {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : EnumMod al.bl a) : a < al.as18Base :=
  (enumMod_subset_bkzMod al.bl h).2

private theorem insMod_lt_as18_ab {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : InsMod al.bl a) : a < al.as18Base :=
  (insMod_subset_bkzMod al.bl h).2

private theorem bkzBase_lt_as18_ab {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : al.bl.bkzBase + 8 * BKZ_EXTRA_WORDS = al.as18Base := rfl

private theorem fplllMod_subset_abkz {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : FPLLLMod al.bl.lay a) : AS18BkzMod al a :=
  ⟨fun heq => al.bl.not_fplllMod_hdr104 (heq ▸ h), fun heq => al.bl.not_fplllMod_hdr120 (heq ▸ h)⟩

private theorem enumMod_subset_abkz {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : EnumMod al.bl a) : AS18BkzMod al a :=
  ⟨fun heq => (enumMod_disjoint_sb104_120 al.bl).1 (heq ▸ h),
   fun heq => (enumMod_disjoint_sb104_120 al.bl).2 (heq ▸ h)⟩

private theorem insMod_subset_abkz {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : InsMod al.bl a) : AS18BkzMod al a :=
  ⟨fun heq => (insMod_disjoint_sb104_120 al.bl).1 (heq ▸ h),
   fun heq => (insMod_disjoint_sb104_120 al.bl).2 (heq ▸ h)⟩

private theorem oracleMod_subset_abkz {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {a : Nat} (h : OracleMod al a) : AS18BkzMod al a := by
  have hsb := sb_le_bkz_ab al.bl
  have has18 : al.bl.bkzBase ≤ al.as18Base := by unfold AS18Layout.as18Base BkzLayout.bkzEnd; omega
  unfold AS18BkzMod OracleMod AS18Layout.AS18Mod at *
  rcases h with ⟨h | h, _⟩ | rfl | h | h
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · unfold OFF_BKZ_M; exact ⟨by omega, by omega⟩
  · exact h.2
  · simp only [InRange, FPLayout.tb] at h; exact ⟨by omega, by omega⟩

private theorem slot20_lt_pow64 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : lay.slot 20 + 8 * FP_L_W ≤ 2 ^ 64 := by
  have h := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64
  rwa [one_mul] at h

private theorem bAddr_in_bRange {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c : Nat} (hr : r < k) (hc : c < k) :
    InRange (lay.bAddr r c) lay.bBase lay.btmpBase ∧
    lay.bAddr r c + 8 * FP_L_B ≤ lay.btmpBase := by
  have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
  have hr1 : (r + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, one_mul] at hc1 hr1
  have hstride : lay.bStride = k * (8 * FP_L_B) := by unfold FPLayout.bStride; ring
  have hc2 : c * (8 * FP_L_B) + 8 * FP_L_B ≤ lay.bStride := by rw [hstride]; exact hc1
  have hlb : 0 < FP_L_B := by decide
  unfold FPLayout.bAddr FPLayout.btmpBase InRange; omega

private theorem muAddr_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b : Nat} (ha : a < k) (hb : b < a) :
    lay.muAddr a b + 8 * FP_L_MU ≤ lay.sbEnd := by
  have htri : a * (a - 1) / 2 + b + 1 ≤ k * (k - 1) / 2 := by
    have hle : a ≤ k - 1 := by omega
    have h2 : (a + 1) * a / 2 ≤ k * (k - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul ha hle)
    have h3 : (a + 1) * a = a * (a - 1) + 2 * a := by
      cases a with | zero => omega | succ a' => simp only [Nat.add_sub_cancel]; ring
    have h4 : (a + 1) * a / 2 = a * (a - 1) / 2 + a := by
      rw [h3, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega
  have hmul := Nat.mul_le_mul_right (8 * FP_L_MU) htri
  unfold FPLayout.muAddr FPLayout.muTriIdx FPLayout.sbEnd
  simp only [FP_L_MU] at hmul ⊢; omega

private theorem dAddr_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j : Nat} (hj : j < k) :
    lay.dAddr j + 8 * FP_L_W ≤ lay.sbEnd := by
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at h1
  unfold FPLayout.dAddr FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase; omega

private theorem bkzHdr_lt_pow64 {regions : MemoryRegions} {k inL outL : Nat}
    (bl : BkzLayout regions k inL outL) {off : Nat} (hoff : off < 8 * BKZ_EXTRA_WORDS) :
    bl.bkzBase + off < 2 ^ 64 := by
  have h := bl.hbkz_lt; unfold BkzLayout.bkzBase; omega

private theorem as18Hdr_lt_pow64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {off : Nat} (hoff : off < 8 * AS18_HDR_WORDS) :
    al.as18Base + off < 2 ^ 64 := by
  have h := al.has18_lt
  unfold AS18Layout.as18Base BkzLayout.bkzEnd at h ⊢
  unfold AS18_EXTRA_WORDS at h
  unfold AS18_HDR_WORDS at h hoff; omega

private theorem slotGen_lt_pow64 {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)) :
    al.slotGenAddr t.val idx.val < 2 ^ 64 := by
  have h := (al.slotGen_word_ok t.isLt idx.isLt).1; unfold MEMORY_BYTES at h; omega

private theorem step_mv_ex {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 (0 : BitVec 12))))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [sext12_zero, BitVec.add_zero]) hrd

-- =====================================================================
-- 4. Certified RV64IM `as18_bkz_run` (`2714..2760`) & `run_as18_bkz_main`
-- =====================================================================

/-- Loop-invariant bundle between BKZ-44 position steps. -/
private structure ABkzInv {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (B0 : Fin k → Fin k → Int)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (gen_id : Nat) (s : State) : Prop where
  hregs : FPRegs al.bl.lay s
  htone : getS s (al.bl.lay.slot 20) FP_L_W = 1
  hsame : SameRowLat B B0
  inv : FPCholeskyInv B MU D k FP_P (339 / 250)
  hB : ∀ r c (hr : r < k) (hc : c < k), getS s (al.bl.lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩
  hMU : ∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b
  hD : ∀ j, j < k → getS s (al.bl.lay.dAddr j) FP_L_W = D j
  hgen : rdW s (al.as18Base + OFF_AS18_GEN_ID) = BitVec.ofNat 64 gen_id
  htle : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), (rdW s (al.slotGenAddr t.val idx.val)).toNat ≤ gen_id

/-- Deterministic post-oracle segment `2742..2752` (`lbl_abkz_chk_found` → `lbl_abkz_pos_lp`):
if `found = 1`, runs `fpbkz_insert(pos, m_ins)` + `fplll_run`, then increments `pos` and jumps to `2726`. -/
private theorem as18_bkz_chk_insert_fplll {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {pos m m_ins found gen_id tour ret : Nat} {best_c : Fin m_ins → Int} {s : State}
    (hpos_lt : pos < k - 1) (hm_le : m ≤ 44) (hm_ins_le : m_ins ≤ m) (hstop : pos + m ≤ k)
    (hfound01 : found = 0 ∨ found = 1)
    (hins_ok : found = 1 →
      2 ≤ m_ins ∧
      rdW s (al.bl.bkzBase + OFF_M) = BitVec.ofNat 64 m_ins ∧
      (∃ u : Fin m_ins, best_c u ≠ 0) ∧
      (∀ u : Fin m_ins, (best_c u).natAbs < 2 ^ 37) ∧
      (∑ u : Fin m_ins, (best_c u).natAbs) < 2 ^ 39 ∧
      (∀ u : Fin m_ins, rdW s (al.bl.bestCAddr u.val) = BitVec.ofInt 64 (best_c u)))
    (hinv : ABkzInv al B0 B MU D gen_id s)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_chk_found))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 found)
    (hpos_mem : rdW s (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hra_mem : rdW s (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret))
    (htour_mem : rdW s (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cyInsert k 44 + cyFPLLL k (2 * maxSwaps192 k + k) + 60)
        (cyInsert k 44 + cyFPLLL k (2 * maxSwaps192 k + k) + 60) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_lp) ∧
      MemExcept s sf (AS18BkzMod al) ∧
      ABkzInv al B0 Bf MUf Df gen_id sf ∧
      rdW sf (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 (pos + 1) ∧
      rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour ∧
      (∀ j, j ≤ k → (j ≤ pos ∨ pos + m ≤ j) → bD (gramMat Bf) j ≤ bD (gramMat B) j) ∧
      (found = 0 → Bf = B) ∧
      (found = 1 → (bD (gramMat Bf) (pos + 1) : ℚ) ≤
        (bD (gramMat B) pos : ℚ) * projSqNormQ B pos m_ins (by omega) best_c) := by
  have hk1 : 1 ≤ k := by omega
  have hbkz_lt := al.bl.hbkz_lt
  have has18_lt := al.has18_lt
  have hpos_w := al.bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := al.bl.hdr_word_ok (w := 4) (by decide)
  have hsb_lt_bkz := sb_le_bkz_ab al.bl
  have hbkz_eq_as18 := bkzBase_lt_as18_ab al
  -- Helper for `lbl_abkz_pos_next` (`2748..2752` → `2726`)
  have hpos_next : ∀ (u : State) (Bu : Fin k → Fin k → Int) (MUu : Nat → Nat → Int) (Du : Nat → Int),
      u.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_next) →
      ABkzInv al B0 Bu MUu Du gen_id u →
      rdW u (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW u (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW u (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour →
      ∃ sf : State, GuardedRunsLe regions u sf 14 16 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_lp) ∧
        MemExcept u sf (AS18BkzMod al) ∧
        ABkzInv al B0 Bu MUu Du gen_id sf ∧
        rdW sf (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 (pos + 1) ∧
        rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        rdW sf (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour := by
    intro u Bu MUu Du hpcu hinvu hposu hrau htouru
    obtain ⟨u1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2748)
      (by omega) hpcu dec_2748
      (pc_jal_bwd (idx := 2748) (off := 2091940) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hinvu.hregs
    have hregs1 := fpRegs_of_get_base_ab hr1 hinvu.hregs
    obtain ⟨u2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := u1)
      (idx := 2749) (addr := al.bl.bkzBase + OFF_POS) (by omega) hpc1 dec_2749
      (by rw [hx28_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs2 := fpRegs_of_ne_ab hr2 not_isSReg_x5 hregs1
    obtain ⟨u3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := u2)
      (idx := 2750) (rd := .x5) (rs1 := .x5) (a := pos) (off := 1) (by omega) hpc2 dec_2750
      (by rw [hx5_2, rdW_of_mem_eq hm1, hposu]) (by decide) (by decide) (by decide)
    have hregs3 := fpRegs_of_ne_ab hr3 not_isSReg_x5 hregs2
    obtain ⟨u4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := u3)
      (idx := 2751) (addr := al.bl.bkzBase + OFF_POS) (by omega) hpc3 dec_2751
      (by rw [(hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1),
              show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.1 hpos_w.2.1 hpos_w.2.2
    have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
    obtain ⟨u5, r5, hpc5, hm5, hr5⟩ := step_j_ex (regions := regions) (s := u4)
      (idx := 2752) (target := lbl_abkz_pos_lp) (by omega) hpc4 dec_2752
      (pc_jal_bwd (idx := 2752) (off := 2097048) (target := 2726) (by decide) (by decide) (by omega) (by omega))
    have hmeq3_u : u3.mem = u.mem := hm3.trans (hm2.trans hm1)
    have hmem5_u : MemExcept u u5 (fun a => a = al.bl.bkzBase + OFF_POS) :=
      ((MemExcept.of_mem_eq hmeq3_u _).trans (fun a ha hn => hfr4 a ha hn)).trans (MemExcept.of_mem_eq hm5 _)
    have hr := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
    refine ⟨u5, hr.mono (by omega) (by omega), hpc5,
      hmem5_u.mono (fun a ha => by subst ha; unfold AS18BkzMod OFF_POS; omega),
      ⟨FPRegs.of_sregs (fun r _ => hr5 r) hregs4,
       by rw [hmem5_u.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw heq => by
            unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
              FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb OFF_POS at heq; omega)]
          exact hinvu.htone,
       hinvu.hsame, hinvu.inv,
       fun r c hr hc => by
         rw [hmem5_u.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by
           have hbr := (bAddr_in_bRange al.bl.lay hr hc).2
           have : al.bl.lay.btmpBase ≤ al.bl.bkzBase := by
             unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
           unfold OFF_POS at heq; omega)]
         exact hinvu.hB r c hr hc,
       fun a b ha hb => by
         rw [hmem5_u.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by
           have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
           unfold BkzLayout.bkzBase OFF_POS at heq; omega)]
         exact hinvu.hMU a b ha hb,
       fun j hj => by
         rw [hmem5_u.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw heq => by
           have hd_hi := dAddr_le_sbEnd al.bl.lay hj
           unfold BkzLayout.bkzBase OFF_POS at heq; omega)]
         exact hinvu.hD j hj,
       by rw [hmem5_u _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_GEN_ID AS18_HDR_WORDS; decide))
            (by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_POS OFF_AS18_GEN_ID BKZ_EXTRA_WORDS; omega)]; exact hinvu.hgen,
       fun t idx => by
         rw [hmem5_u _ (slotGen_lt_pow64 al t idx)
            (by have hge : al.as18Base ≤ al.slotGenAddr t.val idx.val := by
                  unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega
                unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_POS BKZ_EXTRA_WORDS at *; omega)]
         exact hinvu.htle t idx⟩,
      by rw [rdW_of_mem_eq hm5, hwr4, hx5_3],
      by rw [hmem5_u _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (by unfold OFF_RA_RUN OFF_POS; omega)]; exact hrau,
      by rw [hmem5_u _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_TOUR AS18_HDR_WORDS; decide))
           (by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_POS OFF_AS18_TOUR BKZ_EXTRA_WORDS; omega)]; exact htouru⟩
  rcases hfound01 with rfl | rfl
  · -- `found = 0`: BEQ x10, x0, 24 jumps to `lbl_abkz_pos_next` (2748)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (regions := regions) (s := s)
      (idx := 2742) (target := lbl_abkz_pos_next) (by omega) hpc dec_2742
      (by dsimp only [execInstrBr]; rw [hx10, getReg_x0]; simp only [BitVec.ofNat_eq_ofNat, beq_self_eq_true, ite_true, hpc]
          exact congrArg s.setPC (pc_branch_fwd (idx := 2742) (off := 24) (target := 2748) (by decide) (by omega)))
    have hinv1 : ABkzInv al B0 B MU D gen_id s1 :=
      ⟨FPRegs.of_sregs (fun r _ => hr1 r) hinv.hregs,
       by rw [getS_of_mem_eq hm1]; exact hinv.htone, hinv.hsame, hinv.inv,
       fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hinv.hB r c hr hc,
       fun a b ha hb => by rw [getS_of_mem_eq hm1]; exact hinv.hMU a b ha hb,
       fun j hj => by rw [getS_of_mem_eq hm1]; exact hinv.hD j hj,
       by rw [rdW_of_mem_eq hm1]; exact hinv.hgen,
       fun t idx => by rw [rdW_of_mem_eq hm1]; exact hinv.htle t idx⟩
    obtain ⟨sf, rf, hpcf, hmemf, hinvf, hposf, hraf, htourf⟩ :=
      hpos_next s1 B MU D hpc1 hinv1 (by rw [rdW_of_mem_eq hm1]; exact hpos_mem)
        (by rw [rdW_of_mem_eq hm1]; exact hra_mem) (by rw [rdW_of_mem_eq hm1]; exact htour_mem)
    exact ⟨sf, B, MU, D, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by omega) (by omega),
      hpcf, (MemExcept.of_mem_eq hm1 _).trans hmemf, hinvf, hposf, hraf, htourf,
      fun _ _ _ => le_rfl, fun _ => rfl, fun h => by omega⟩
  · -- `found = 1`: fall through 2742 → 2743..2747 (`fpbkz_insert` + `fplll_run`) → 2748
    obtain ⟨hm_ins2, hm_ins_mem, hnz, hmax, hsum, hc_mem⟩ := hins_ok rfl
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2742) (target := 2743) (by omega) hpc dec_2742 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10, getReg_x0]; simp only [show (BitVec.ofNat 64 1 == 0#64) = false by decide,
            Bool.false_eq_true, ite_false, hpc, pc_add4]; rfl)
    have hregs1 := FPRegs.of_sregs (fun r _ => hr1 r) hinv.hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2743)
      (by omega) hpc1 dec_2743
      (pc_jal_bwd (idx := 2743) (off := 2091960) (target := 1445) (by decide) (by decide) (by omega) (by omega))
      hregs1
    have hregs2 := fpRegs_of_get_base_ab hr2 hregs1
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2744) (addr := al.bl.bkzBase + OFF_POS) (by omega) hpc2 dec_2744
      (by rw [hx28_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
    have hregs3 := fpRegs_of_ne_ab hr3 not_isSReg_x10 hregs2
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 2745) (addr := al.bl.bkzBase + OFF_M) (by omega) hpc3 dec_2745
      (by rw [(hr3 .x28 (by decide)).trans hx28_2, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl,
              bv64_add_sext12_nat (by decide)]; rfl)
      hm_w.toRead.1 hm_w.toRead.2.1 hm_w.toRead.2.2 (by decide)
    have hregs4 := fpRegs_of_ne_ab hr4 not_isSReg_x11 hregs3
    obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4)
      (idx := 2746) (target := lbl_fpbkz_insert) (rd := .x1) (by omega) hpc4 dec_2746
      (pc_jal_bwd (idx := 2746) (off := 2093236) (target := 1767) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs5 := fpRegs_of_ne_ab hr5 not_isSReg_x1 hregs4
    have hmeq5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hB_sq := (bkz44_lll_bounds hk1 hk64 hdet0 hrows0 hinv.hsame hinv.inv).2.2.1
    obtain ⟨s6, Bins, r6, hpc6, hregs6, hmem6, hpos6, hB6, hlat6, hdet6, hbD6, hbD_ins, hsq6⟩ :=
      run_fpbkz_insert al.bl (pos := pos) hm_ins2 (by omega) (by omega) (ret := 2747) (by omega)
        B hinv.inv.hdet hB_sq best_c hnz hmax hsum hpc5 hx1_5
        (by rw [(hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans hx10_3),
                rdW_of_mem_eq (hm2.trans hm1), hpos_mem])
        (by rw [(hr5 .x11 (by decide)).trans hx11_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hm_ins_mem])
        hregs5
        (fun u => by rw [rdW_of_mem_eq hmeq5_s]; exact hc_mem u)
        (fun r c hr hc => by rw [getS_of_mem_eq hmeq5_s]; exact hinv.hB r c hr hc)
    obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (regions := regions) (s := s6)
      (idx := 2747) (target := lbl_fplll_run) (rd := .x1) (by omega) hpc6 dec_2747
      (pc_jal_bwd (idx := 2747) (off := 2090032) (target := 967) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs7 := fpRegs_of_ne_ab hr7 not_isSReg_x1 hregs6
    have htone_7 : getS s7 (al.bl.lay.slot 20) FP_L_W = 1 := by
      rw [getS_of_mem_eq hm7, hmem6.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw hi => by
            unfold FP_L_W at hw
            rcases hi with heq | hi
            · have hq : FP_L_W = 14 := rfl
              unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
                FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb OFF_RA_SUB at heq; omega
            · rcases hi with hi | hi | hi | hi
              · have hq : FP_L_W = 14 := rfl
                simp only [InRange, FPLayout.slot, FPLayout.tb, FP_L_B] at hi; omega
              · have hq : FP_L_W = 14 := rfl
                simp only [InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb] at hi; omega
              · have hq : FP_L_W = 14 := rfl
                simp only [InRange, FPLayout.slot, BkzLayout.bkzBase, FPLayout.sbEnd, FPLayout.muBase,
                  FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                  FPLayout.tb, OFF_POS] at hi; omega
              · have hq : FP_L_W = 14 := rfl
                simp only [InRange, FPLayout.slot, BkzLayout.bkzBase, FPLayout.sbEnd, FPLayout.muBase,
                  FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                  FPLayout.tb, OFF_BEST_C] at hi; omega),
          getS_of_mem_eq hmeq5_s]
      exact hinv.htone
    have hphi := hadamard_lllPhi_bound_192 p Bins hdet6 hsq6 hk2
    have hswaps_eq : p.e_half * 192 * (k * (k - 1) / 2) = maxSwaps192 k := by
      unfold maxSwaps192; rw [hp_eh]
    rw [hswaps_eq] at hphi
    obtain ⟨s8, Bf, MUf, Df, r8, hpc8, hregs8, hmem8, htone8, hlat8, hinv8, hbD8, hB8, hD8, hMU8⟩ :=
      run_fplll_run al.bl.lay p Bins hk2 (ret := lbl_abkz_pos_next) (by unfold lbl_abkz_pos_next; decide) hdet6
        (fun r hr => hp_M ▸ hsq6 r hr) hphi hpc7 hx1_7 hregs7 htone_7
        (fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc)
    have hinv8' : FPCholeskyInv Bf MUf Df k FP_P (339 / 250) := by rwa [hp_alpha] at hinv8
    have hmem8_s : MemExcept s s8 (fun a => InsMod al.bl a ∨ FPLLLMod al.bl.lay a) :=
      ((MemExcept.of_mem_eq hmeq5_s _).trans (hmem6.mono fun _ h => Or.inl h)).trans
        ((MemExcept.of_mem_eq hm7 _).trans (hmem8.mono fun _ h => Or.inr h))
    have hlt_as18_8 : ∀ a, (InsMod al.bl a ∨ FPLLLMod al.bl.lay a) → a < al.as18Base := fun a h => by
      rcases h with h | h
      · exact insMod_lt_as18_ab al h
      · exact (fplllMod_lt_bkz_ab al.bl h).trans_le (by unfold AS18Layout.as18Base BkzLayout.bkzEnd; omega)
    have hinv_s8 : ABkzInv al B0 Bf MUf Df gen_id s8 :=
      ⟨hregs8, htone8, sameRowLat_trans hlat8 (sameRowLat_trans hlat6 hinv.hsame), hinv8',
       hB8, hMU8, hD8,
       by rw [hmem8_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_GEN_ID AS18_HDR_WORDS; decide))
            (fun h => by have := hlt_as18_8 _ h; unfold OFF_AS18_GEN_ID at *; omega)]; exact hinv.hgen,
       fun t idx => by
         rw [hmem8_s _ (slotGen_lt_pow64 al t idx)
            (fun h => by
              have h1 := hlt_as18_8 _ h
              have h2 : al.as18Base ≤ al.slotGenAddr t.val idx.val := by
                unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega
              omega)]
         exact hinv.htle t idx⟩
    have hpos_8 : rdW s8 (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
      rw [hmem8 _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_POS BKZ_EXTRA_WORDS; decide))
            (fun h => by have := fplllMod_lt_bkz_ab al.bl h; unfold OFF_POS at *; omega),
          rdW_of_mem_eq hm7, hpos6]
    have hra_8 : rdW s8 (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hmem8_s _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (by
            rintro (h | h)
            · rcases h with h | h
              · unfold OFF_RA_RUN OFF_RA_SUB at h; omega
              · rcases h with h | h | h | h
                · simp only [InRange, FPLayout.slot, BkzLayout.bkzBase, FPLayout.sbEnd, FPLayout.muBase,
                    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase,
                    FPLayout.tb, OFF_RA_RUN, FP_L_B, FP_L_W, FP_L_BTMP, FP_L_MU] at h; omega
                · simp only [InRange, BkzLayout.bkzBase, FPLayout.sbEnd, FPLayout.muBase,
                    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, OFF_RA_RUN] at h; omega
                · simp only [InRange, OFF_RA_RUN, OFF_POS] at h; omega
                · simp only [InRange, OFF_RA_RUN, OFF_BEST_C] at h; omega
            · have := fplllMod_lt_bkz_ab al.bl h; unfold OFF_RA_RUN at *; omega)]
      exact hra_mem
    have htour_8 : rdW s8 (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour := by
      rw [hmem8_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_TOUR AS18_HDR_WORDS; decide))
            (fun h => by have := hlt_as18_8 _ h; unfold OFF_AS18_TOUR at *; omega)]
      exact htour_mem
    obtain ⟨sf, rf, hpcf, hmemf, hinvf, hposf, hraf, htourf⟩ :=
      hpos_next s8 Bf MUf Df hpc8 hinv_s8 hpos_8 hra_8 htour_8
    have hcy_ins_le : cyInsert k m_ins ≤ cyInsert k 44 := by
      unfold cyInsert cyInsAbsLp cyInsNegCol cyInsOuter
      have := Nat.mul_le_mul_right (cyInsWhile k + 27) (show m_ins - 1 ≤ 44 - 1 by omega)
      have := Nat.mul_le_mul_right (26 + 3 * k * (10 * FP_L_B + 11)) (show m_ins ≤ 44 by omega)
      have := Nat.mul_le_mul_right (146 * k + 12 + 35) (show m_ins ≤ 44 by omega); omega
    have hr_all := ((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
      (((GuardedRunsLe.of_exact r7).thenDo r8).thenDo rf)
    have hmem_all : MemExcept s sf (AS18BkzMod al) :=
      (hmem8_s.mono fun a h => by
        rcases h with h | h
        · exact insMod_subset_abkz al h
        · exact fplllMod_subset_abkz al h).trans hmemf
    refine ⟨sf, Bf, MUf, Df, hr_all.mono (by omega) (by omega), hpcf, hmem_all, hinvf, hposf, hraf, htourf,
      fun j hj hside => (hbD8 j hj).trans (by rw [hbD6 j (by omega)]),
      fun h => by omega,
      fun _ => (Int.cast_le (R := ℚ).mpr (hbD8 (pos + 1) (by omega))).trans hbD_ins⟩

/-- Single BKZ-44 position step (`2726..2752` → `2726`) via `RandSpec` returning `good : Bool`:
- If `m < 27`, calls deterministic `run_fpbkz_enum` (`Pr[good = false] = 0`).
- If `27 ≤ m ≤ 44`, calls randomized `run_as18_oracle` (`Pr[good = false] ≤ ENNReal.ofReal (1 / 50000)`).
On ALL paths in `support`, preserves `ABkzInv`, advances `pos` by `1`, advances `gen_id` by `≤ (if m < 27 then 0 else 4)`,
and satisfies `bD Bf j ≤ bD B j` for `j ≤ pos ∨ pos + m ≤ j`.
On `good = true` paths, achieves the Blichfeldt bound at `pos + 1`. -/
private theorem as18_bkz_pos_step {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {pos gen_id tour ret : Nat} {s : State}
    (hpos_lt : pos < k - 1) (hgen_lt : gen_id + AS18_ORACLE_LADDERS < 2 ^ 63)
    (hinv : ABkzInv al B0 B MU D gen_id s)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_lp))
    (hpos_mem : rdW s (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos)
    (hra_mem : rdW s (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret))
    (htour_mem : rdW s (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour) :
    let m := min 44 (k - pos)
    ∃ comp : ProbComp Bool,
      Pr{let ok ← comp}[ok = false] ≤ (if m < 27 then 0 else ENNReal.ofReal (1 / 50000)) ∧
      RandSpec regions s (cyAS18PosStep k) (cyAS18PosStep k) comp (fun ok sf =>
        ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (gen_id' : Nat),
          gen_id' ≤ gen_id + (if m < 27 then 0 else AS18_ORACLE_LADDERS) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_lp) ∧
          MemExcept s sf (AS18BkzMod al) ∧
          ABkzInv al B0 Bf MUf Df gen_id' sf ∧
          rdW sf (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 (pos + 1) ∧
          rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
          rdW sf (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour ∧
          (∀ j, j ≤ k → (j ≤ pos ∨ pos + m ≤ j) → bD (gramMat Bf) j ≤ bD (gramMat B) j) ∧
          (ok = true →
            (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
              ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) *
                (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))))) := by
  classical
  intro m
  have hk1 : 1 ≤ k := by omega
  have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
  have hm44 : m ≤ 44 := by dsimp [m]; omega
  have hstop : pos + m ≤ k := by dsimp [m]; omega
  have hbkz_lt := al.bl.hbkz_lt
  have has18_lt := al.has18_lt
  have hpos_w := al.bl.hdr_word_ok (w := 3) (by decide)
  have hm_w := al.bl.hdr_word_ok (w := 4) (by decide)
  have hsb_lt_bkz := sb_le_bkz_ab al.bl
  have hbkz_eq_as18 := bkzBase_lt_as18_ab al
  -- 2726..2738: load pos, check pos < k - 1, compute m = min(k - pos, 44), store m, set a0=pos, a1=m
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2726)
    (by omega) hpc dec_2726
    (pc_jal_bwd (idx := 2726) (off := 2092028) (target := 1445) (by decide) (by decide) (by omega) (by omega))
    hinv.hregs
  have hregs1 := fpRegs_of_get_base_ab hr1 hinv.hregs
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 2727) (addr := al.bl.bkzBase + OFF_POS) (by omega) hpc1 dec_2727
    (by rw [hx28_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hpos_w.toRead.1 hpos_w.toRead.2.1 hpos_w.toRead.2.2 (by decide)
  have hregs2 := fpRegs_of_ne_ab hr2 not_isSReg_x5 hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (s := s2)
    (idx := 2728) (rd := .x6) (a := k) (by omega) hpc2 dec_2728
    hregs2.hx8 (by omega) (by omega) (by decide)
  have hregs3 := fpRegs_of_ne_ab hr3 not_isSReg_x6 hregs2
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
    (idx := 2729) (target := 2730) (by omega) hpc3 dec_2729
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [(hr3 .x5 (by decide)).trans hx5_2, rdW_of_mem_eq hm1, hpos_mem, hx6_3,
            bv64_slt_true_ab hpos_lt (by omega)]
        simp only [not_true_eq_false, ↓reduceIte, hpc3, pc_add4])
  have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_sub_nat_ex (regions := regions) (s := s4)
    (idx := 2730) (rd := .x7) (a := k) (b := pos) (by omega) hpc4 dec_2730
    hregs4.hx8 ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans (hx5_2.trans (by rw [rdW_of_mem_eq hm1, hpos_mem]))))
    (by omega) (by omega) (by decide)
  have hregs5 := fpRegs_of_ne_ab hr5 not_isSReg_x7 hregs4
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_li_nat_ex (regions := regions) (s := s5)
    (idx := 2731) (rd := .x6) (rd_nat := 44) (by omega) hpc5 dec_2731 (by decide) (by decide) (by decide)
  have hregs6 := fpRegs_of_ne_ab hr6 not_isSReg_x6 hregs5
  have hmin_step : ∃ s7 : State, GuardedRunsLe regions s6 s7 2 2 ∧
      s7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_m_ok) ∧
      s7.mem = s6.mem ∧ FPRegs al.bl.lay s7 ∧
      s7.getReg .x5 = BitVec.ofNat 64 pos ∧
      s7.getReg .x7 = BitVec.ofNat 64 m ∧
      s7.getReg .x28 = BitVec.ofNat 64 al.bl.bkzBase := by
    have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 pos :=
      (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans
        ((hr3 .x5 (by decide)).trans (hx5_2.trans (by rw [rdW_of_mem_eq hm1, hpos_mem])))))
    have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 (k - pos) := (hr6 .x7 (by decide)).trans hx7_5
    have hx28_6 : s6.getReg .x28 = BitVec.ofNat 64 al.bl.bkzBase :=
      (hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))))
    by_cases hlt44 : k - pos < 44
    · have hm_eq : m = k - pos := by dsimp [m]; omega
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_br_ex (regions := regions) (s := s6)
        (idx := 2732) (target := lbl_abkz_m_ok) (by omega) hpc6 dec_2732
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_6, hx6_6, bv64_slt_true_ab hlt44 (by decide)]
            simp only [ite_true, hpc6]
            exact congrArg s6.setPC (pc_branch_fwd (idx := 2732) (off := 8) (target := 2734) (by decide) (by omega)))
      exact ⟨s7, (GuardedRunsLe.of_exact r7).mono (by omega) (by omega), hpc7, hm7,
        FPRegs.of_sregs (fun r _ => hr7 r) hregs6,
        (hr7 .x5).trans hx5_6, (hr7 .x7).trans (by rw [hx7_6, hm_eq]), (hr7 .x28).trans hx28_6⟩
    · have hm_eq : m = 44 := by dsimp [m]; omega
      obtain ⟨s7a, r7a, hpc7a, hm7a, hr7a⟩ := step_br_ex (regions := regions) (s := s6)
        (idx := 2732) (target := 2733) (by omega) hpc6 dec_2732
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx7_6, hx6_6, bv64_slt_false_ab (by omega) (by omega)]
            simp only [Bool.false_eq_true, ite_false, hpc6, pc_add4])
      have hregs7a := FPRegs.of_sregs (fun r _ => hr7a r) hregs6
      obtain ⟨s7, r7b, hpc7, hm7b, hx7_7, hr7b⟩ := step_mv_ex (regions := regions) (s := s7a)
        (idx := 2733) (rd := .x7) (rs1 := .x6) (by omega) hpc7a dec_2733 (by decide)
      exact ⟨s7, ((GuardedRunsLe.of_exact r7a).thenDo (GuardedRunsLe.of_exact r7b)).mono (by omega) (by omega),
        hpc7, hm7b.trans hm7a, fpRegs_of_ne_ab hr7b not_isSReg_x7 hregs7a,
        (hr7b .x5 (by decide)).trans ((hr7a .x5).trans hx5_6),
        hx7_7.trans ((hr7a .x6).trans (by rw [hx6_6, hm_eq])),
        (hr7b .x28 (by decide)).trans ((hr7a .x28).trans hx28_6)⟩
  obtain ⟨s7, r7, hpc7, hm7, hregs7, hx5_7, hx7_7, hx28_7⟩ := hmin_step
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 2734) (addr := al.bl.bkzBase + OFF_M) (by omega) hpc7 dec_2734
    (by rw [hx28_7, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hm_w.1 hm_w.2.1 hm_w.2.2
  have hregs8 := FPRegs.of_sregs (fun r _ => hr8 r) hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_mv_ex (regions := regions) (s := s8)
    (idx := 2735) (rd := .x10) (rs1 := .x5) (by omega) hpc8 dec_2735 (by decide)
  have hregs9 := fpRegs_of_ne_ab hr9 not_isSReg_x10 hregs8
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_mv_ex (regions := regions) (s := s9)
    (idx := 2736) (rd := .x11) (rs1 := .x7) (by omega) hpc9 dec_2736 (by decide)
  have hregs10 := fpRegs_of_ne_ab hr10 not_isSReg_x11 hregs9
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_li_nat_ex (regions := regions) (s := s10)
    (idx := 2737) (rd := .x6) (rd_nat := 27) (by omega) hpc10 dec_2737 (by decide) (by decide) (by decide)
  have hregs11 := fpRegs_of_ne_ab hr11 not_isSReg_x6 hregs10
  have hmeq7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hmeq11_8 : s11.mem = s8.mem := hm11.trans (hm10.trans hm9)
  have hmem11_s : MemExcept s s11 (fun a => a = al.bl.bkzBase + OFF_M) :=
    ((MemExcept.of_mem_eq hmeq7_s _).trans (fun a ha hn => hfr8 a ha hn)).trans (MemExcept.of_mem_eq hmeq11_8 _)
  have hx7_11 : s11.getReg .x7 = BitVec.ofNat 64 m :=
    (hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7).trans hx7_7)))
  have hx10_11 : s11.getReg .x10 = BitVec.ofNat 64 pos :=
    (hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans (hx10_9.trans ((hr8 .x5).trans hx5_7)))
  have hx11_11 : s11.getReg .x11 = BitVec.ofNat 64 m :=
    (hr11 .x11 (by decide)).trans (hx11_10.trans ((hr9 .x7 (by decide)).trans ((hr8 .x7).trans hx7_7)))
  have hr_pre := (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
    (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)
  have hlll := bkz44_lll_bounds hk1 hk64 hdet0 hrows0 hinv.hsame hinv.inv
  by_cases hm27 : m < 27
  · -- Branch 1 (`m < 27`): jump to `2741` (`run_fpbkz_enum`), deterministic `pure true`!
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_br_ex (regions := regions) (s := s11)
      (idx := 2738) (target := lbl_abkz_use_enum) (by omega) hpc11 dec_2738
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_11, hx6_11, bv64_slt_true_ab hm27 (by decide)]
          simp only [ite_true, hpc11]
          exact congrArg s11.setPC (pc_branch_fwd (idx := 2738) (off := 12) (target := 2741) (by decide) (by omega)))
    have hregs12 := FPRegs.of_sregs (fun r _ => hr12 r) hregs11
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12)
      (idx := 2741) (target := lbl_fpbkz_enum) (rd := .x1) (by omega) hpc12 dec_2741
      (pc_jal_bwd (idx := 2741) (off := 2091996) (target := 1452) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs13 := fpRegs_of_ne_ab hr13 not_isSReg_x1 hregs12
    have hmem13_s : MemExcept s s13 (fun a => a = al.bl.bkzBase + OFF_M) :=
      hmem11_s.trans (MemExcept.of_mem_eq (hm13.trans hm12) _)
    obtain ⟨s14, found, best_c, r14, hpc14, hregs14, hmem14, hx10_14, hpos14, hm14, hf01, hf1_ok, hblich⟩ :=
      run_fpbkz_enum al.bl hk64 hinv.inv (by omega : 2 ≤ m) (by omega) hstop (ret := lbl_abkz_chk_found) (by unfold lbl_abkz_chk_found; decide)
        hlll.1 (hlll.2.1 pos (by omega)) hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11).trans hx11_11))
        hregs13
        (fun r hr => by
          rw [hmem13_s.getS_eq (al.bl.lay.dAddr_ok hr).lt_pow64 (fun w hw heq => by
            have hd_hi := dAddr_le_sbEnd al.bl.lay hr
            unfold BkzLayout.bkzBase OFF_M at heq; omega)]
          exact hinv.hD r hr)
        (fun a b ha hb => by
          rw [hmem13_s.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by
            have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
            unfold BkzLayout.bkzBase OFF_M at heq; omega)]
          exact hinv.hMU a b ha hb)
    have hmem14_s : MemExcept s s14 (fun a => a = al.bl.bkzBase + OFF_M ∨ EnumMod al.bl a) :=
      (hmem13_s.mono fun _ h => Or.inl h).trans (hmem14.mono fun _ h => Or.inr h)
    have henum_split : ∀ a, EnumMod al.bl a → a < al.bl.lay.slot 20 ∨ al.bl.bkzBase + 8 ≤ a := by
      intro a h
      rcases h with h | h | h | h
      · rcases h with h | h | h | h
        · exact Or.inl h.2
        · left; unfold MulsHdr InRange at h; unfold FPLayout.slot FPLayout.tb; omega
        · left; unfold DivHdr InRange at h; unfold FPLayout.slot FPLayout.tb; omega
        · right; unfold InRange OFF_FOUND at h; omega
      · right; unfold OFF_RA_SUB at h; omega
      · right; unfold OFF_POS at h; omega
      · right; unfold OFF_M at h; omega
    have hslot20_b : al.bl.lay.slot 20 ≤ al.bl.lay.bBase := by
      unfold FPLayout.slot FPLayout.bBase FPLayout.tb FP_L_W; omega
    have hinv14 : ABkzInv al B0 B MU D gen_id s14 :=
      ⟨hregs14,
       by rw [hmem14_s.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw hi => by
            have hhi : al.bl.lay.slot 20 + 8 * w < al.bl.bkzBase := by
              unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
                FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W at *; omega
            rcases hi with heq | hi
            · unfold OFF_M at heq; omega
            · have := henum_split _ hi; omega)]
          exact hinv.htone,
       hinv.hsame, hinv.inv,
       fun r c hr hc => by
         rw [hmem14_s.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw hi => by
           have hbr := bAddr_in_bRange al.bl.lay hr hc
           have hbt : al.bl.lay.btmpBase ≤ al.bl.bkzBase := by
             unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
           unfold InRange at hbr
           rcases hi with heq | hi
           · unfold OFF_M at heq; omega
           · have := henum_split _ hi; omega)]
         exact hinv.hB r c hr hc,
       fun a b ha hb => by
         rw [hmem14_s.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw hi => by
           have hm_lo : al.bl.lay.bBase ≤ al.bl.lay.muAddr a b := by
             unfold FPLayout.muAddr FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase; omega
           have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
           rcases hi with heq | hi
           · unfold BkzLayout.bkzBase OFF_M at heq; omega
           · have := henum_split _ hi; unfold BkzLayout.bkzBase at this; omega)]
         exact hinv.hMU a b ha hb,
       fun j hj => by
         rw [hmem14_s.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw hi => by
           have hd_lo : al.bl.lay.bBase ≤ al.bl.lay.dAddr j := by
             unfold FPLayout.dAddr FPLayout.dBase FPLayout.btmpBase FPLayout.bBase; omega
           have hd_hi := dAddr_le_sbEnd al.bl.lay hj
           rcases hi with heq | hi
           · unfold BkzLayout.bkzBase OFF_M at heq; omega
           · have := henum_split _ hi; unfold BkzLayout.bkzBase at this; omega)]
         exact hinv.hD j hj,
       by rw [hmem14_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_GEN_ID AS18_HDR_WORDS; decide)) (by
            rintro (heq | h)
            · unfold OFF_M OFF_AS18_GEN_ID BKZ_EXTRA_WORDS at *; omega
            · have := enumMod_lt_as18_ab al h; unfold OFF_AS18_GEN_ID at *; omega)]; exact hinv.hgen,
       fun t idx => by
         rw [hmem14_s _ (slotGen_lt_pow64 al t idx) (by
           have hge : al.as18Base ≤ al.slotGenAddr t.val idx.val := by
             unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega
           rintro (heq | h)
           · unfold OFF_M BKZ_EXTRA_WORDS at *; omega
           · have := enumMod_lt_as18_ab al h; omega)]
         exact hinv.htle t idx⟩
    have hra14 : rdW s14 (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hmem14_s _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (by
        rintro (heq | h)
        · unfold OFF_RA_RUN OFF_M at heq; omega
        · have := henum_split _ h
          have hslot_lt_bkz : al.bl.lay.slot 20 ≤ al.bl.bkzBase := by
            unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
              FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W; omega
          unfold OFF_RA_RUN at *; omega)]
      exact hra_mem
    have htour14 : rdW s14 (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour := by
      rw [hmem14_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_TOUR AS18_HDR_WORDS; decide)) (by
        rintro (heq | h)
        · unfold OFF_M OFF_AS18_TOUR BKZ_EXTRA_WORDS at *; omega
        · have := enumMod_lt_as18_ab al h; unfold OFF_AS18_TOUR at *; omega)]
      exact htour_mem
    obtain ⟨sf, Bf, MUf, Df, r15, hpcf, hmem15, hinvf, hposf, hraf, htourf, hmono, hf0_eq, hf1_bD⟩ :=
      as18_bkz_chk_insert_fplll al p B0 hp_alpha hp_M hp_eh hk2 hk64 hdet0 hrows0
        hpos_lt hm44 le_rfl hstop hf01
        (fun hf1 => by
          obtain ⟨hnz, hmax, hsum, hc_m, _⟩ := hf1_ok hf1
          exact ⟨hm_ge2, hm14, hnz, fun u => (hmax u).trans (by decide), hsum.trans (by decide), hc_m⟩)
        hinv14 hpc14 hx10_14 hpos14 hra14 htour14
    have hr_det := (((hr_pre.thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14).thenDo r15
    have hmem_all : MemExcept s sf (AS18BkzMod al) :=
      (hmem14_s.mono fun a h => by
        rcases h with rfl | h
        · unfold AS18BkzMod OFF_M; omega
        · exact enumMod_subset_abkz al h).trans hmem15
    have hbD_good : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
        ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) *
          (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) := by
      have hbl := blichConst_le_44 hm_ge2 hm44
      have hgm_nn : 0 ≤ (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) :=
        Real.rpow_nonneg (Finset.prod_nonneg fun u _ => by exact_mod_cast (bStar_props B hinv.inv.hdet (pos + u.val) (by omega)).2.1.le) _
      have hbD0_nn : (0 : ℝ) ≤ (bD (gramMat B) pos : ℝ) := by exact_mod_cast (bD_gram_pos B hinv.inv.hdet (by omega)).le
      rcases hf01 with rfl | rfl
      · rw [hf0_eq rfl]
        have hgs := hblich rfl
        have hstep_bD : (bD (gramMat B) (pos + 1) : ℝ) = (bD (gramMat B) pos : ℝ) * (gsSqQ B pos (by omega) : ℝ) := by
          have hq := bD_eq_prod_gsSqQ B hinv.inv.hdet (show pos + 1 ≤ k by omega)
          have hq0 := bD_eq_prod_gsSqQ B hinv.inv.hdet (show pos ≤ k by omega)
          have hR : (bD (gramMat B) (pos + 1) : ℝ) = ∏ j : Fin (pos + 1), (gsSqQ B j.val (by omega) : ℝ) := by
            simpa using congrArg (Rat.cast (K := ℝ)) hq
          have hR0 : (bD (gramMat B) pos : ℝ) = ∏ j : Fin pos, (gsSqQ B j.val (by omega) : ℝ) := by
            simpa using congrArg (Rat.cast (K := ℝ)) hq0
          rw [hR, hR0, Fin.prod_univ_castSucc]; rfl
        rw [hstep_bD]
        have hle := hgs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl (by norm_num)) hgm_nn)
        exact mul_le_mul_of_nonneg_left hle hbD0_nn
      · have hproj := (hf1_ok rfl).2.2.2.2
        have h1 : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) * (projSqNormQ B pos m hstop best_c : ℝ) := by
          have hR := Rat.cast_le (K := ℝ).mpr (hf1_bD rfl); push_cast at hR; exact hR
        have hle := hproj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbl (by norm_num)) hgm_nn)
        exact h1.trans (mul_le_mul_of_nonneg_left hle hbD0_nn)
    refine ⟨pure true, by rw [if_pos hm27, prEvent_pure]; simp,
      (hr_det.mono (by unfold cyAS18PosStep; omega) (by unfold cyAS18PosStep; omega)).toRandSpec.map (fun _ => true) |>.weaken
        le_rfl le_rfl (fun ok st ⟨_, hok, hst⟩ => by
          subst hst; subst hok
          exact ⟨Bf, MUf, Df, gen_id, by rw [if_pos hm27]; omega, hpcf, hmem_all, hinvf, hposf, hraf, htourf, hmono, fun _ => hbD_good⟩)⟩
  · -- Branch 2 (`27 ≤ m ≤ 44`): fall through 2738 → 2739 (`run_as18_oracle`) → 2740 → 2742!
    have hpos37 : pos ≤ 37 := by dsimp [m] at hm27; omega
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_br_ex (regions := regions) (s := s11)
      (idx := 2738) (target := 2739) (by omega) hpc11 dec_2738
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7_11, hx6_11, bv64_slt_false_ab (by omega) (by omega)]
          simp only [Bool.false_eq_true, ite_false, hpc11, pc_add4])
    have hregs12 := FPRegs.of_sregs (fun r _ => hr12 r) hregs11
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12)
      (idx := 2739) (target := lbl_as18_oracle) (rd := .x1) (by omega) hpc12 dec_2739
      (pc_jal_bwd (idx := 2739) (off := 2095936) (target := 2435) (by decide) (by decide) (by omega) (by omega))
      (by decide)
    have hregs13 := fpRegs_of_ne_ab hr13 not_isSReg_x1 hregs12
    have hmem13_s : MemExcept s s13 (fun a => a = al.bl.bkzBase + OFF_M) :=
      hmem11_s.trans (MemExcept.of_mem_eq (hm13.trans hm12) _)
    -- Run `run_as18_oracle` (`2435..2713` → `2740`)
    have hor_spec := run_as18_oracle al (D := D) (MU := MU) (pos := pos) (m := m) (gen_id := gen_id)
      (ret := 2740) hk1 hstop (by omega) hm44 hgen_lt (by omega)
      hlll.2.2.2.1 hlll.2.2.2.2.1 (hlll.2.2.2.2.2.2 pos hpos37 (by omega))
      hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10).trans hx10_11))
      ((hr13 .x11 (by decide)).trans ((hr12 .x11).trans hx11_11))
      hregs13
      (by rw [hmem13_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_GEN_ID AS18_HDR_WORDS; decide))
            (by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_M OFF_AS18_GEN_ID BKZ_EXTRA_WORDS; omega)]; exact hinv.hgen)
      (fun t idx => by
        rw [hmem13_s _ (slotGen_lt_pow64 al t idx)
            (by have hge : al.as18Base ≤ al.slotGenAddr t.val idx.val := by
                  unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase; omega
                unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_M BKZ_EXTRA_WORDS at *; omega)]
        exact hinv.htle t idx)
      (fun a b ha hb => by
        rw [hmem13_s.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by
          have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
          unfold BkzLayout.bkzBase OFF_M at heq; omega)]
        exact hinv.hMU a b ha hb)
      (fun j hj => by
        rw [hmem13_s.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw heq => by
          have hd_hi := dAddr_le_sbEnd al.bl.lay hj
          unfold BkzLayout.bkzBase OFF_M at heq; omega)]
        exact hinv.hD j hj)
    -- Strengthen `hor_spec` with the probability-1 support invariant `rv64AS18Oracle_valid_prob_one`!
    have hvalid1 := rv64AS18Oracle_valid_prob_one hk64 hinv.inv (by omega : 2 ≤ m) hm44 hstop
    have hor_strong := hor_spec.strengthen_prob_one hvalid1
    -- Define the `good` predicate matching `rv64AS18Oracle_sound`
    set m' := oracleTrim D pos m
    have hm'_le : m' ≤ m := oracleTrim_le D pos m
    have hstop' : pos + m' ≤ k := by omega
    let gm : ℝ := (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
    let target : ℝ := (10001 / 10000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * gm
    -- Use the EXACT predicate from `rv64AS18Oracle_sound`!
    let GoodP : (Nat × Bool × (Fin m' → Int)) → Prop := fun res =>
      (res.2.1 = true →
        res.2.2 ≠ 0 ∧
        (projSqNormQ B pos m' hstop' res.2.2 : ℝ) ≤ target) ∧
      (res.2.1 = false → (gsSqQ B pos (by omega) : ℝ) ≤ target)
    have hsound := rv64AS18Oracle_sound hk64 hinv.inv hm_ge2 hm44 hstop hlll.2.2.2.2.2.1
    have hgood_ge : ENNReal.ofReal (1 - 1 / 50000) ≤
        Pr{let res ← rv64AS18Oracle D MU pos m hm44}[GoodP res] := by
      refine hsound.trans (prEvent_mono_of_support _ _ _ fun res _ hres => ?_)
      rcases res with ⟨n, flg, vec⟩
      dsimp only at hres ⊢
      obtain ⟨_, ht, hf⟩ := hres
      exact ⟨fun h => ⟨(ht h).1, (ht h).2.1⟩, hf⟩
    -- Compose `2726..2739` + `run_as18_oracle` + `2740 (J 2742)` + `as18_bkz_chk_insert_fplll`!
    have hor_full := ((hr_pre.thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenRand hor_strong
    have horacle_split : ∀ a, OracleMod al a →
        a < al.bl.lay.slot 20 ∨ (al.bl.bkzBase + OFF_M ≤ a ∧ a ≠ al.as18Base + OFF_AS18_TOUR) := by
      intro a h
      rcases h with ⟨h | h, hne⟩ | heq | h | h
      · right; exact ⟨by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_M BKZ_EXTRA_WORDS at *; omega, hne⟩
      · right; exact ⟨by unfold OFF_BEST_C OFF_M at *; omega, hne⟩
      · right; exact ⟨by unfold OFF_BKZ_M OFF_M at *; omega,
          by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_BKZ_M OFF_AS18_TOUR BKZ_EXTRA_WORDS at *; omega⟩
      · left; unfold InRange at h; unfold FPLayout.slot FPLayout.tb; omega
      · left; have := h.2; unfold FPLayout.slot FP_L_W at *; omega
    have hslot20_b2 : al.bl.lay.slot 20 ≤ al.bl.lay.bBase := by
      unfold FPLayout.slot FPLayout.bBase FPLayout.tb FP_L_W; omega
    have hor_det := hor_full.thenDet (S2 := 1 + (cyInsert k 44 + cyFPLLL k (2 * maxSwaps192 k + k) + 60))
      (C2 := 1 + (cyInsert k 44 + cyFPLLL k (2 * maxSwaps192 k + k) + 60))
      (Post2 := fun res sf =>
        ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (gen_id' : Nat),
          gen_id' ≤ gen_id + AS18_ORACLE_LADDERS ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_lp) ∧
          MemExcept s sf (AS18BkzMod al) ∧
          ABkzInv al B0 Bf MUf Df gen_id' sf ∧
          rdW sf (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 (pos + 1) ∧
          rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
          rdW sf (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour ∧
          (∀ j, j ≤ k → (j ≤ pos ∨ pos + m ≤ j) → bD (gramMat Bf) j ≤ bD (gramMat B) j) ∧
          (GoodP res →
            (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) *
              ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * gm)))
      (fun res s14 ⟨hval, hpc14, hregs14, hmem14, hx10_14, hres1, hfound_ok, gen_id', hgen_le', hgen14, htle14⟩ => by
        rcases res with ⟨n, flg, vec⟩
        dsimp only at hval hres1 hfound_ok hx10_14 ⊢
        -- 2740: JAL x0, 8 → 2742 (`lbl_abkz_chk_found`)
        obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14)
          (idx := 2740) (target := lbl_abkz_chk_found) (by omega) hpc14 dec_2740
          (pc_jal_fwd (idx := 2740) (off := 8) (target := 2742) (by decide) (by omega))
        have hregs15 := FPRegs.of_sregs (fun r _ => hr15 r) hregs14
        have hmem15_s : MemExcept s s15 (fun a => a = al.bl.bkzBase + OFF_M ∨ OracleMod al a) :=
          (hmem13_s.mono fun _ h => Or.inl h).trans ((hmem14.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm15 _))
        have hinv15 : ABkzInv al B0 B MU D gen_id' s15 :=
          ⟨hregs15,
           by rw [hmem15_s.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw hi => by
                have hhi : al.bl.lay.slot 20 + 8 * w < al.bl.bkzBase := by
                  unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
                    FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W at *; omega
                rcases hi with heq | hi
                · unfold OFF_M at heq; omega
                · rcases horacle_split _ hi with hlt | ⟨hge, _⟩ <;> omega)]
              exact hinv.htone,
           hinv.hsame, hinv.inv,
           fun r c hr hc => by
             rw [hmem15_s.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw hi => by
               have hbr := bAddr_in_bRange al.bl.lay hr hc
               have hbt : al.bl.lay.btmpBase ≤ al.bl.bkzBase := by
                 unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
               unfold InRange at hbr
               rcases hi with heq | hi
               · unfold OFF_M at heq; omega
               · rcases horacle_split _ hi with hlt | ⟨hge, _⟩ <;> omega)]
             exact hinv.hB r c hr hc,
           fun a b ha hb => by
             rw [hmem15_s.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw hi => by
               have hm_lo : al.bl.lay.bBase ≤ al.bl.lay.muAddr a b := by
                 unfold FPLayout.muAddr FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase; omega
               have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
               rcases hi with heq | hi
               · unfold BkzLayout.bkzBase OFF_M at heq; omega
               · rcases horacle_split _ hi with hlt | ⟨hge, _⟩
                 · omega
                 · unfold BkzLayout.bkzBase OFF_M at hge; omega)]
             exact hinv.hMU a b ha hb,
           fun j hj => by
             rw [hmem15_s.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw hi => by
               have hd_lo : al.bl.lay.bBase ≤ al.bl.lay.dAddr j := by
                 unfold FPLayout.dAddr FPLayout.dBase FPLayout.btmpBase FPLayout.bBase; omega
               have hd_hi := dAddr_le_sbEnd al.bl.lay hj
               rcases hi with heq | hi
               · unfold BkzLayout.bkzBase OFF_M at heq; omega
               · rcases horacle_split _ hi with hlt | ⟨hge, _⟩
                 · omega
                 · unfold BkzLayout.bkzBase OFF_M at hge; omega)]
             exact hinv.hD j hj,
           by rw [rdW_of_mem_eq hm15]; exact hgen14,
           fun t idx => by rw [rdW_of_mem_eq hm15]; exact htle14 t idx⟩
        have hslot_lt_bkz2 : al.bl.lay.slot 20 ≤ al.bl.bkzBase := by
          unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
            FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb FP_L_W; omega
        have hpos15 : rdW s15 (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos := by
          rw [hmem15_s _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_POS BKZ_EXTRA_WORDS; decide)) (by
            rintro (heq | h)
            · unfold OFF_POS OFF_M at heq; omega
            · rcases horacle_split _ h with hlt | ⟨hge, _⟩ <;> unfold OFF_POS OFF_M at * <;> omega)]
          exact hpos_mem
        have hra15 : rdW s15 (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
          rw [hmem15_s _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (by
            rintro (heq | h)
            · unfold OFF_RA_RUN OFF_M at heq; omega
            · rcases horacle_split _ h with hlt | ⟨hge, _⟩ <;> unfold OFF_RA_RUN OFF_M at * <;> omega)]
          exact hra_mem
        have htour15 : rdW s15 (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour := by
          rw [hmem15_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_TOUR AS18_HDR_WORDS; decide)) (by
            rintro (heq | h)
            · unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_TOUR OFF_M BKZ_EXTRA_WORDS at heq; omega
            · rcases horacle_split _ h with hlt | ⟨_, hne⟩
              · unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_TOUR at *; omega
              · exact hne rfl)]
          exact htour_mem
        obtain ⟨sf, Bf, MUf, Df, r16, hpcf, hmem16, hinvf, hposf, hraf, htourf, hmono, hf0_eq, hf1_bD⟩ :=
          as18_bkz_chk_insert_fplll al p B0 hp_alpha hp_M hp_eh hk2 hk64 hdet0 hrows0
            hpos_lt hm44 hm'_le hstop (by cases flg <;> simp)
            (fun hf1 => by
              have hflgt : flg = true := by cases flg <;> simp at hf1 ⊢
              obtain ⟨hm'2, hne, hcb1, hcb2⟩ := hval.2 hflgt
              obtain ⟨_, hm_m, hbc_m⟩ := hfound_ok hflgt
              have hnz : ∃ u : Fin m', vec u ≠ 0 := by
                by_contra hall; push Not at hall; exact hne (funext hall)
              refine ⟨hm'2, by rw [rdW_of_mem_eq hm15]; simpa [m', ← hres1, OFF_BKZ_M, OFF_M] using hm_m, hnz, fun u => ?_, ?_, fun u => by rw [rdW_of_mem_eq hm15]; exact hbc_m u⟩
              · have h1 := hcb1 u
                have hnat : ((vec u).natAbs : Int) = |vec u| := Int.natCast_natAbs _
                omega
              · have h2 : (∑ u : Fin m', (vec u).natAbs) ≤ 2 ^ 38 := by exact_mod_cast hcb2
                omega)
            hinv15 hpc15 ((hr15 .x10).trans hx10_14) hpos15 hra15 htour15
        have hmem_all : MemExcept s sf (AS18BkzMod al) :=
          (hmem15_s.mono fun a h => by
            rcases h with rfl | h
            · unfold AS18BkzMod OFF_M; omega
            · exact oracleMod_subset_abkz al h).trans hmem16
        refine ⟨sf, (GuardedRunsLe.of_exact r15).thenDo r16, Bf, MUf, Df, gen_id', hgen_le',
          hpcf, hmem_all, hinvf, hposf, hraf, htourf, hmono, fun hgood => ?_⟩
        obtain ⟨hgt, hgf⟩ := hgood
        have h1005 : target ≤ (1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) * gm := by
          dsimp only [target]
          have hgm_nn : 0 ≤ gm := Real.rpow_nonneg (Finset.prod_nonneg fun u _ => by exact_mod_cast (bStar_props B hinv.inv.hdet (pos + u.val) (by omega)).2.1.le) _
          have hbn_nn : (0 : ℝ) ≤ (blichNum44 m : ℝ) / 10000 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hbn_nn) hgm_nn
        have hbD0_nn : (0 : ℝ) ≤ (bD (gramMat B) pos : ℝ) := by exact_mod_cast (bD_gram_pos B hinv.inv.hdet (by omega)).le
        cases flg with
        | false =>
          rw [hf0_eq rfl]
          have hstep_bD : (bD (gramMat B) (pos + 1) : ℝ) = (bD (gramMat B) pos : ℝ) * (gsSqQ B pos (by omega) : ℝ) := by
            have hq := bD_eq_prod_gsSqQ B hinv.inv.hdet (show pos + 1 ≤ k by omega)
            have hq0 := bD_eq_prod_gsSqQ B hinv.inv.hdet (show pos ≤ k by omega)
            have hR : (bD (gramMat B) (pos + 1) : ℝ) = ∏ j : Fin (pos + 1), (gsSqQ B j.val (by omega) : ℝ) := by
              simpa using congrArg (Rat.cast (K := ℝ)) hq
            have hR0 : (bD (gramMat B) pos : ℝ) = ∏ j : Fin pos, (gsSqQ B j.val (by omega) : ℝ) := by
              simpa using congrArg (Rat.cast (K := ℝ)) hq0
            rw [hR, hR0, Fin.prod_univ_castSucc]; rfl
          rw [hstep_bD]
          exact mul_le_mul_of_nonneg_left ((hgf rfl).trans h1005) hbD0_nn
        | true =>
          have h1 : (bD (gramMat Bf) (pos + 1) : ℝ) ≤ (bD (gramMat B) pos : ℝ) * (projSqNormQ B pos m' hstop' vec : ℝ) := by
            have hR := Rat.cast_le (K := ℝ).mpr (hf1_bD rfl); push_cast at hR; exact hR
          exact h1.trans (mul_le_mul_of_nonneg_left ((hgt rfl).2.trans h1005) hbD0_nn))
    -- Map `res` to `ok : Bool := decide (GoodP res)`
    let comp : ProbComp Bool := (fun res => decide (GoodP res)) <$> rv64AS18Oracle D MU pos m hm44
    have hcomp_err : Pr{let ok ← comp}[ok = false] ≤ ENNReal.ofReal (1 / 50000) := by
      dsimp only [comp]; rw [prEvent_map]
      have heq : Pr{let res ← rv64AS18Oracle D MU pos m hm44}[decide (GoodP res) = false] =
          Pr{let res ← rv64AS18Oracle D MU pos m hm44}[¬ GoodP res] := by
        congr 1; congr 1; funext res; simp [decide_eq_false_iff_not]
      rw [heq]
      exact prEvent_not_le_of_ge _ GoodP (by norm_num) (by norm_num) hgood_ge
    have hcy_or_le : cyAS18Oracle m ≤ cyAS18Oracle 44 := by
      unfold cyAS18Oracle cyOrLadStep cyOrSampStep cyKlein cyKleinStep
      have h1 : m * 800 ≤ 44 * 800 := Nat.mul_le_mul_right 800 hm44
      have h2 : m * (6000 + m * 800 + cyS1d AS18_KLEIN_R) ≤ 44 * (6000 + 44 * 800 + cyS1d AS18_KLEIN_R) :=
        Nat.mul_le_mul hm44 (by omega)
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)) _
    refine ⟨comp, by rw [if_neg hm27]; exact hcomp_err,
      (hor_det.map (fun res => decide (GoodP res))).weaken
        (by unfold cyAS18PosStep; omega) (by unfold cyAS18PosStep; omega)
        (fun ok sf ⟨res, hok, Bf, MUf, Df, gen_id', hgen', hpcf, hmemf, hinvf, hposf, hraf, htourf, hmono, hgood⟩ =>
          ⟨Bf, MUf, Df, gen_id', by rw [if_neg hm27]; exact hgen', hpcf, hmemf, hinvf, hposf, hraf, htourf, hmono,
            fun hokt => hgood (of_decide_eq_true (hok.trans hokt))⟩)⟩

/-- Exact count of AS18 randomized oracle calls in the remaining `rem` positions (`pos + rem = k - 1`):
position `pos` calls AS18 iff `k - pos ≥ 27`, i.e., `rem ≥ 26`. -/
def as18PosCalls (rem : Nat) : Nat := if rem ≤ 25 then 0 else rem - 25

/-- Full single-tour position loop `2726..2753` (`lbl_abkz_pos_lp` → `lbl_abkz_tour_inc`). -/
private theorem as18_bkz_pos_loop {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    {tour ret : Nat} (hret : ret < 2 ^ 60) :
    ∀ (rem pos gen_id : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      pos + rem = k - 1 →
      gen_id + as18PosCalls rem * AS18_ORACLE_LADDERS + 12 < 2 ^ 63 →
      ABkzInv al B0 B MU D gen_id s →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2726) →
      rdW s (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 pos →
      rdW s (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour →
      ∃ (comp : ProbComp Bool),
        Pr{let ok ← comp}[ok = false] ≤ (as18PosCalls rem : ENNReal) * ENNReal.ofReal (1 / 50000) ∧
        RandSpec regions s
          (rem * cyAS18PosStep k + 20) (rem * cyAS18PosStep k + 20) comp
          (fun ok sf =>
            ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int)
              (gen_id' : Nat) (S : Nat → Nat → ℝ),
              gen_id' ≤ gen_id + as18PosCalls rem * AS18_ORACLE_LADDERS ∧
              sf.pc = BitVec.ofNat 64 (4096 + 4 * 2753) ∧
              MemExcept s sf (AS18BkzMod al) ∧
              ABkzInv al B0 Bf MUf Df gen_id' sf ∧
              rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
              rdW sf (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour ∧
              (1 ≤ pos → bD (gramMat Bf) 1 ≤ bD (gramMat B) 1) ∧
              S pos = logProf44 B ∧
              S (k - 1) = logProf44 Bf ∧
              (∀ t, pos ≤ t → t ≤ k - 1 → S t 0 = 0 ∧ S t k = logProf44 B0 k) ∧
              (∀ t, pos ≤ t → t < k - 1 → ∀ j, j ≤ k →
                (j ≤ t ∨ t + min 44 (k - t) ≤ j) → S (t + 1) j ≤ S t j) ∧
              (ok = true → ∀ t, pos ≤ t → t < k - 1 →
                let m := min 44 (k - t)
                S (t + 1) (t + 1) ≤
                  ((m : ℝ) - 1) / (m : ℝ) * S t t + (1 : ℝ) / (m : ℝ) * S t (t + m) + bkz44Clog m / 2) ∧
              (ok = true → pos = 0 → k ≤ 53 →
                (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)))) := by
  have hk1 := al.bl.lay.hk1
  have hbkz_lt := al.bl.hbkz_lt
  have hw_pos := al.bl.hdr_word_ok (w := 3) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro pos gen_id B MU D s hpr hgen_lt hinv hpc hpos_mem hra_mem htour_mem
    have hpos_eq : pos = k - 1 := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2726) (by omega) hpc dec_2726
      (pc_jal_bwd (idx := 2726) (off := 2092028) (target := 1445) (by decide) (by decide) (by decide) (by decide)) hinv.hregs
    have hregs1 := fpRegs_of_get_base_ab hr1 hinv.hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2727) (rd := .x5) (addr := al.bl.bkzBase + 24) (by omega) hpc1 dec_2727
      (by rw [hx28_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw_pos.toRead.1 hw_pos.toRead.2.1 hw_pos.toRead.2.2 (by decide)
    have hx5_2_val : s2.getReg .x5 = BitVec.ofNat 64 pos := by
      rw [hx5_2, rdW_of_mem_eq hm1]; exact hpos_mem
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_neg1_ex (regions := regions) (s := s2)
      (idx := 2728) (rd := .x6) (a := k) (by omega) hpc2 dec_2728
      ((hr2 .x8 (by decide)).trans hregs1.hx8) (by omega) (by omega) (by decide)
    have hx6_3_val : s3.getReg .x6 = BitVec.ofNat 64 (k - 1) := hx6_3
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2729) (target := 2753) (by omega) hpc3 dec_2729 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2_val, hx6_3_val, hpos_eq,
              bv64_slt_false_ab le_rfl (by omega), hpc3]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2729) (off := 96) (target := 2753) (by decide) (by decide)))
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r hr =>
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr4 r).trans ((hr3 r hne6).trans (hr2 r hne5))) hregs1
    have hr_det : GuardedRunsLe regions s s4 20 20 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide)
    have hlog0 : logProf44 B 0 = 0 := by
      unfold logProf44; simp [bD]
    have hlogk : logProf44 B k = logProf44 B0 k := by
      unfold logProf44
      rw [bD_gram_full_eq_abkz B, bD_gram_full_eq_abkz B0, det_sq_eq_of_sameRowLat_abkz hinv.hsame hdet0]
    refine ⟨pure true, by simp, RandSpec.of_det (hr_det.mono (by omega) (by omega))
      ⟨B, MU, D, gen_id, fun _ => logProf44 B, le_rfl, hpc4, MemExcept.of_mem_eq hmeq _,
        ⟨hregs4, by rw [getS_of_mem_eq hmeq]; exact hinv.htone, hinv.hsame, hinv.inv,
          fun r c hr hc => by rw [getS_of_mem_eq hmeq]; exact hinv.hB r c hr hc,
          fun a b ha hb => by rw [getS_of_mem_eq hmeq]; exact hinv.hMU a b ha hb,
          fun j hj => by rw [getS_of_mem_eq hmeq]; exact hinv.hD j hj,
          by rw [rdW_of_mem_eq hmeq]; exact hinv.hgen,
          fun t idx => by rw [rdW_of_mem_eq hmeq]; exact hinv.htle t idx⟩,
        by rw [rdW_of_mem_eq hmeq]; exact hra_mem,
        by rw [rdW_of_mem_eq hmeq]; exact htour_mem,
        fun _ => le_rfl, rfl, rfl,
        fun _ _ _ => ⟨hlog0, hlogk⟩,
        fun t ht1 ht2 => by omega,
        fun _ t ht1 ht2 => by omega,
        fun _ hpos0 _ => by omega⟩⟩
  | succ rem ih =>
    intro pos gen_id B MU D s hpr hgen_lt hinv hpc hpos_mem hra_mem htour_mem
    have hpos_lt : pos < k - 1 := by omega
    have hcall_eq : as18PosCalls (rem + 1) = (if min 44 (k - pos) < 27 then 0 else 1) + as18PosCalls rem := by
      unfold as18PosCalls; split_ifs <;> omega
    have hgen_step_lt : gen_id + AS18_ORACLE_LADDERS + 4 < 2 ^ 63 := by
      unfold AS18_ORACLE_LADDERS at *; omega
    obtain ⟨comp1, herr1, hspec1⟩ := as18_bkz_pos_step al p B0 hp_alpha hp_M hp_eh hk2 hk64 hdet0 hrows0
      hpos_lt (gen_id := gen_id) (by omega) hinv hpc hpos_mem hra_mem htour_mem
    let inc1 : Nat := if min 44 (k - pos) < 27 then 0 else AS18_ORACLE_LADDERS
    have hgen_inc_eq : gen_id + inc1 + as18PosCalls rem * AS18_ORACLE_LADDERS =
        gen_id + as18PosCalls (rem + 1) * AS18_ORACLE_LADDERS := by
      dsimp only [inc1]; rw [hcall_eq, Nat.add_mul]; split_ifs <;> omega
    have hstep_ih : ∀ ok1 s1,
        (∃ (B1 : Fin k → Fin k → Int) (MU1 : Nat → Nat → Int) (D1 : Nat → Int) (gen_id1 : Nat),
            gen_id1 ≤ gen_id + inc1 ∧
            s1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_abkz_pos_lp) ∧
            MemExcept s s1 (AS18BkzMod al) ∧
            ABkzInv al B0 B1 MU1 D1 gen_id1 s1 ∧
            rdW s1 (al.bl.bkzBase + OFF_POS) = BitVec.ofNat 64 (pos + 1) ∧
            rdW s1 (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
            rdW s1 (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour ∧
            (∀ j, j ≤ k → (j ≤ pos ∨ pos + min 44 (k - pos) ≤ j) → bD (gramMat B1) j ≤ bD (gramMat B) j) ∧
            (ok1 = true →
              let m := min 44 (k - pos)
              (bD (gramMat B1) (pos + 1) : ℝ) ≤
                (bD (gramMat B) pos : ℝ) *
                  ((1005 / 1000 : ℝ) * ((blichNum44 m : ℝ) / 10000) *
                    (∏ u : Fin m, (gsSqQ B (pos + u.val) (by omega) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))))) →
        ∃ (comp2 : ProbComp Bool),
          Pr{let ok2 ← comp2}[ok2 = false] ≤ (as18PosCalls rem : ENNReal) * ENNReal.ofReal (1 / 50000) ∧
          RandSpec regions s1 (rem * cyAS18PosStep k + 20) (rem * cyAS18PosStep k + 20) comp2
            (fun ok2 sf =>
              ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int)
                (gen_id' : Nat) (S : Nat → Nat → ℝ),
                gen_id' ≤ gen_id + as18PosCalls (rem + 1) * AS18_ORACLE_LADDERS ∧
                sf.pc = BitVec.ofNat 64 (4096 + 4 * 2753) ∧
                MemExcept s sf (AS18BkzMod al) ∧
                ABkzInv al B0 Bf MUf Df gen_id' sf ∧
                rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
                rdW sf (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour ∧
                (1 ≤ pos → bD (gramMat Bf) 1 ≤ bD (gramMat B) 1) ∧
                S pos = logProf44 B ∧
                S (k - 1) = logProf44 Bf ∧
                (∀ t, pos ≤ t → t ≤ k - 1 → S t 0 = 0 ∧ S t k = logProf44 B0 k) ∧
                (∀ t, pos ≤ t → t < k - 1 → ∀ j, j ≤ k →
                  (j ≤ t ∨ t + min 44 (k - t) ≤ j) → S (t + 1) j ≤ S t j) ∧
                ((ok1 && ok2) = true → ∀ t, pos ≤ t → t < k - 1 →
                  let m := min 44 (k - t)
                  S (t + 1) (t + 1) ≤
                    ((m : ℝ) - 1) / (m : ℝ) * S t t + (1 : ℝ) / (m : ℝ) * S t (t + m) + bkz44Clog m / 2) ∧
                ((ok1 && ok2) = true → pos = 0 → k ≤ 53 →
                  (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)))) := by
      intro ok1 s1 ⟨B1, MU1, D1, gen_id1, hgen1_le, hpc1, hmem1, hinv1, hpos1, hra1, htour1, hmono1, hstep1⟩
      obtain ⟨comp2, herr2, hspec2⟩ := ih (pos + 1) gen_id1 B1 MU1 D1 s1
        (by omega) (by omega) hinv1 hpc1 hpos1 hra1 htour1
      refine ⟨comp2, herr2, hspec2.weaken le_rfl le_rfl fun ok2 sf ⟨Bf, MUf, Df, gen_id', S_tail, hgen'_le, hpcf, hmem2, hinvf, hraf, htourf, hmono2_1, hSt_lo, hSt_hi, hSt_0k, hSt_mono, hSt_step, _⟩ => ?_⟩
      let S : Nat → Nat → ℝ := fun t j => if t = pos then logProf44 B j else S_tail t j
      have hlog0 : logProf44 B 0 = 0 := by unfold logProf44; simp [bD]
      have hlogk : logProf44 B k = logProf44 B0 k := by
        unfold logProf44
        rw [bD_gram_full_eq_abkz B, bD_gram_full_eq_abkz B0, det_sq_eq_of_sameRowLat_abkz hinv.hsame hdet0]
      refine ⟨Bf, MUf, Df, gen_id', S, by omega, hpcf, hmem1.trans hmem2, hinvf, hraf, htourf,
        fun hpos1_ge => (hmono2_1 (by omega)).trans (hmono1 1 (by omega) (Or.inl hpos1_ge)),
        by funext j; simp [S],
        by funext j; simp only [S, show ¬(k - 1 = pos) by omega, ↓reduceIte]; exact congrFun hSt_hi j,
        fun t ht1 ht2 => by
          dsimp only [S]
          split_ifs with heq
          · exact ⟨hlog0, hlogk⟩
          · exact hSt_0k t (by omega) ht2,
        fun t ht1 ht2 j hj hside => by
          dsimp only [S]
          split_ifs with h1 h2 h3
          · omega
          · omega
          · rw [h3] at hside ⊢
            rw [show S_tail (pos + 1) j = logProf44 B1 j from congrFun hSt_lo j]
            unfold logProf44
            have h1_pos : (0 : ℝ) < (bD (gramMat B1) j : ℝ) := by exact_mod_cast bD_gram_pos B1 hinv1.inv.hdet hj
            have hle : (bD (gramMat B1) j : ℝ) ≤ (bD (gramMat B) j : ℝ) := by exact_mod_cast hmono1 j hj hside
            linarith [Real.log_le_log h1_pos hle]
          · exact hSt_mono t (by omega) ht2 j hj hside,
        fun hboth t ht1 ht2 => by
          have hok1 : ok1 = true := by cases ok1 <;> simp at hboth ⊢
          have hok2 : ok2 = true := by cases ok2 <;> simp at hboth ⊢
          dsimp only [S]
          split_ifs with h1 h2 h3
          · omega
          · omega
          · rw [h3]
            rw [show S_tail (pos + 1) (pos + 1) = logProf44 B1 (pos + 1) from congrFun hSt_lo (pos + 1)]
            exact logProf44_step_of_bD_bound B B1 hinv.inv.hdet hinv1.inv.hdet (by omega) (by omega) (by omega) (hstep1 hok1)
          · exact hSt_step hok2 t (by omega) ht2,
        fun hboth hpos0 hk53 => by
          have hok1 : ok1 = true := by cases ok1 <;> simp at hboth ⊢
          have h1 := hstep1 hok1
          subst hpos0
          simp only [Nat.sub_zero, Nat.zero_add] at h1
          have hbD0_one : (bD (gramMat B) 0 : ℝ) = 1 := by simp [bD]
          rw [hbD0_one, one_mul] at h1
          have hpref := prefix_aeps44_gm_le hk2 hk53 hdet0 hinv.hsame hinv.inv
          have hmono_1 : (bD (gramMat Bf) 1 : ℝ) ≤ (bD (gramMat B1) 1 : ℝ) := by
            exact_mod_cast hmono2_1 (by omega)
          exact hmono_1.trans (h1.trans hpref)⟩
    obtain ⟨comp, herr, hspec⟩ := RandSpec.bind_bool_state hspec1 herr1 hstep_ih
    have herr' : Pr{let ok ← comp}[ok = false] ≤ (as18PosCalls (rem + 1) : ENNReal) * ENNReal.ofReal (1 / 50000) := by
      refine herr.trans ?_
      rw [hcall_eq, Nat.cast_add, add_mul]
      refine add_le_add ?_ le_rfl
      split_ifs <;> simp
    refine ⟨comp, herr', hspec.weaken (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
      (fun ok sf ⟨ok1, s1, ok2, hok, Bf, MUf, Df, gen_id', S, hgen'_le, hpcf, hmemf, hinvf, hraf, htourf, hmono, hSlo, hShi, hS0k, hSmono, hSstep, hSpref⟩ =>
        ⟨Bf, MUf, Df, gen_id', S, hgen'_le, hpcf, hmemf, hinvf, hraf, htourf, hmono, hSlo, hShi, hS0k, hSmono,
          fun hokt => hSstep (hok.symm.trans hokt),
          fun hokt => hSpref (hok.symm.trans hokt)⟩)⟩

/-- Full 12-tour BKZ-44 loop `2720..2758` (`lbl_abkz_tour_lp` → `lbl_abkz_done`). -/
private theorem as18_bkz_tour_loop {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    {ret : Nat} (hret : ret < 2 ^ 60) :
    ∀ (rem tour gen_id : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      tour + rem = AS18_BKZ_TOURS →
      gen_id + rem * as18PosCalls (k - 1) * AS18_ORACLE_LADDERS + 12 < 2 ^ 63 →
      ABkzInv al B0 B MU D gen_id s →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2720) →
      rdW s (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 tour →
      ∃ (comp : ProbComp Bool),
        Pr{let ok ← comp}[ok = false] ≤ ((rem * as18PosCalls (k - 1) : Nat) : ENNReal) * ENNReal.ofReal (1 / 50000) ∧
        RandSpec regions s
          (rem * cyAS18Tour k + 25) (rem * cyAS18Tour k + 25) comp
          (fun ok sf =>
            ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (gen_id' : Nat),
              gen_id' ≤ gen_id + rem * as18PosCalls (k - 1) * AS18_ORACLE_LADDERS ∧
              sf.pc = BitVec.ofNat 64 (4096 + 4 * 2758) ∧
              MemExcept s sf (AS18BkzMod al) ∧
              ABkzInv al B0 Bf MUf Df gen_id' sf ∧
              rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
              (rem = 0 → Bf = B) ∧
              (ok = true → 1 ≤ rem → k ≤ 53 →
                (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
              (ok = true → 54 ≤ k → ∀ c : ℝ, 0 ≤ c →
                (∀ j, j ≤ k → logProf44 B j ≤ (j : ℝ) / (k : ℝ) * logProf44 B0 k +
                  (442 / 10000 : ℝ) * gsWeight k j / 2 + tailOffset k 44 (504 / 100) j + c * gsWeight k j) →
                ∀ j, j ≤ k → logProf44 Bf j ≤ (j : ℝ) / (k : ℝ) * logProf44 B0 k +
                  (442 / 10000 : ℝ) * gsWeight k j / 2 + tailOffset k 44 (504 / 100) j +
                  (36 / 100 : ℝ) ^ rem * c * gsWeight k j)) := by
  have hk1 := al.bl.lay.hk1
  have hbkz_lt := al.bl.hbkz_lt
  have has18_lt := al.has18_lt
  have hw_pos := al.bl.hdr_word_ok (w := 3) (by decide)
  have hw_tour := al.hdr_word_ok (show 11 < AS18_HDR_WORDS by unfold AS18_HDR_WORDS; decide)
  intro rem
  induction rem with
  | zero =>
    intro tour gen_id B MU D s htr hgen_lt hinv hpc hra_mem htour_mem
    have htour_eq : tour = 12 := by unfold AS18_BKZ_TOURS at htr; omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2720) (by omega) hpc dec_2720
      (pc_jal_bwd (idx := 2720) (off := 2093972) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hinv.hregs
    have hregs1 := fpRegs_of_get_base_ab hr1 hinv.hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2721) (rd := .x5) (addr := al.as18Base + 88) (by omega) hpc1 dec_2721
      (by rw [hx28_1, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hw_tour.toRead.1 hw_tour.toRead.2.1 hw_tour.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2722) (rd := .x6) (rs1 := .x0) (a := 0) (off := 12) (by omega) hpc2 dec_2722 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2723) (target := 2758) (by omega) hpc3 dec_2723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 88 = al.as18Base + OFF_AS18_TOUR from rfl,
              htour_mem, htour_eq, hx6_3, hpc3]
          simp only [show (BitVec.ofNat 64 12).ult (BitVec.ofNat 64 (0 + 12)) = false by decide,
            Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2723) (off := 140) (target := 2758) (by decide) (by decide)))
    have hmeq : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r hr =>
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr4 r).trans ((hr3 r hne6).trans (hr2 r hne5))) hregs1
    have hr_det : GuardedRunsLe regions s s4 25 25 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide)
    refine ⟨pure true, by simp, RandSpec.of_det (hr_det.mono (by omega) (by omega))
      ⟨B, MU, D, gen_id, by omega, hpc4, MemExcept.of_mem_eq hmeq _,
        ⟨hregs4, by rw [getS_of_mem_eq hmeq]; exact hinv.htone, hinv.hsame, hinv.inv,
          fun r c hr hc => by rw [getS_of_mem_eq hmeq]; exact hinv.hB r c hr hc,
          fun a b ha hb => by rw [getS_of_mem_eq hmeq]; exact hinv.hMU a b ha hb,
          fun j hj => by rw [getS_of_mem_eq hmeq]; exact hinv.hD j hj,
          by rw [rdW_of_mem_eq hmeq]; exact hinv.hgen,
          fun t idx => by rw [rdW_of_mem_eq hmeq]; exact hinv.htle t idx⟩,
        by rw [rdW_of_mem_eq hmeq]; exact hra_mem,
        fun _ => rfl,
        fun _ h1 _ => by omega,
        fun _ _ c _ hc j hj => by simpa using hc j hj⟩⟩
  | succ rem ih =>
    intro tour gen_id B MU D s htr hgen_lt hinv hpc hra_mem htour_mem
    have htour_lt : tour < 12 := by unfold AS18_BKZ_TOURS at htr; omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2720) (by omega) hpc dec_2720
      (pc_jal_bwd (idx := 2720) (off := 2093972) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hinv.hregs
    have hregs1 := fpRegs_of_get_base_ab hr1 hinv.hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2721) (rd := .x5) (addr := al.as18Base + 88) (by omega) hpc1 dec_2721
      (by rw [hx28_1, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hw_tour.toRead.1 hw_tour.toRead.2.1 hw_tour.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2722) (rd := .x6) (rs1 := .x0) (a := 0) (off := 12) (by omega) hpc2 dec_2722 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2723) (target := 2724) (by omega) hpc3 dec_2723 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 88 = al.as18Base + OFF_AS18_TOUR from rfl,
              htour_mem, hx6_3, hpc3]
          have hult : (BitVec.ofNat 64 tour).ult (BitVec.ofNat 64 (0 + 12)) = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hult]; simp only [not_true_eq_false, Bool.false_eq_true, ↓reduceIte, pc_add4])
    have hregs4 : FPRegs al.bl.lay s4 :=
      FPRegs.of_sregs (fun r hr =>
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr4 r).trans ((hr3 r hne6).trans (hr2 r hne5))) hregs1
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2724) (by omega) hpc4 dec_2724
      (pc_jal_bwd (idx := 2724) (off := 2092036) (target := 1445) (by decide) (by decide) (by decide) (by decide)) hregs4
    have hregs5 := fpRegs_of_get_base_ab hr5 hregs4
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
      (idx := 2725) (addr := al.bl.bkzBase + 24) (by omega) hpc5 dec_2725
      (by rw [hx28_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hw_pos.1 hw_pos.2.1 hw_pos.2.2
    have hregs6 := FPRegs.of_sregs (fun r _ => hr6 r) hregs5
    have hmeq5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hmem6_s : MemExcept s s6 (fun a => a = al.bl.bkzBase + OFF_POS) := fun a ha hne => by
      rw [hfr6 a ha hne, rdW_of_mem_eq hmeq5_s]
    have hsb_bkz := sb_le_bkz_ab al.bl
    have hinv6 : ABkzInv al B0 B MU D gen_id s6 :=
      ⟨hregs6,
       by rw [hmem6_s.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw heq => by
            unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
              FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb OFF_POS at heq; omega)]
          exact hinv.htone,
       hinv.hsame, hinv.inv,
       fun r c hr hc => by
         rw [hmem6_s.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by
           have hbr := (bAddr_in_bRange al.bl.lay hr hc).2
           have hbt : al.bl.lay.btmpBase ≤ al.bl.bkzBase := by
             unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
           unfold OFF_POS at heq; omega)]
         exact hinv.hB r c hr hc,
       fun a b ha hb => by
         rw [hmem6_s.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by
           have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
           unfold BkzLayout.bkzBase OFF_POS at heq; omega)]
         exact hinv.hMU a b ha hb,
       fun j hj => by
         rw [hmem6_s.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw heq => by
           have hd_hi := dAddr_le_sbEnd al.bl.lay hj
           unfold BkzLayout.bkzBase OFF_POS at heq; omega)]
         exact hinv.hD j hj,
       by rw [hmem6_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_GEN_ID AS18_HDR_WORDS; decide))
            (by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_GEN_ID OFF_POS BKZ_EXTRA_WORDS; omega)]
          exact hinv.hgen,
       fun t idx => by
         rw [hmem6_s _ (slotGen_lt_pow64 al t idx)
           (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18Layout.as18Base
                 BkzLayout.bkzEnd OFF_POS BKZ_EXTRA_WORDS; omega)]
         exact hinv.htle t idx⟩
    have hr_pre : GuardedRunsLe regions s s6 40 40 :=
      (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo r5).thenDo (GuardedRunsLe.of_exact r6)).mono (by decide) (by decide)
    have hgen_tour_lt : gen_id + as18PosCalls (k - 1) * AS18_ORACLE_LADDERS + 12 < 2 ^ 63 := by
      have h1 : as18PosCalls (k - 1) ≤ (rem + 1) * as18PosCalls (k - 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos rem)
      have h2 := Nat.mul_le_mul_right AS18_ORACLE_LADDERS h1; omega
    obtain ⟨comp1, herr1, hpos_lp⟩ := as18_bkz_pos_loop al p B0 hp_alpha hp_M hp_eh hk2 hk64 hdet0 hrows0
      (tour := tour) hret (k - 1) 0 gen_id B MU D s6 (by omega) hgen_tour_lt hinv6 hpc6
      (hwr6.trans (getReg_x0 _))
      (by rw [hmem6_s _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (by unfold OFF_RA_RUN OFF_POS; omega)]; exact hra_mem)
      (by rw [hmem6_s _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_TOUR AS18_HDR_WORDS; decide))
            (by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_TOUR OFF_POS BKZ_EXTRA_WORDS; omega)]; exact htour_mem)
    have htour_step := (hr_pre.thenRand hpos_lp).thenDet (S2 := 30) (C2 := 30)
      (Post2 := fun ok1 s11 =>
        ∃ (B1 : Fin k → Fin k → Int) (MU1 : Nat → Nat → Int) (D1 : Nat → Int) (gen_id1 : Nat) (S : Nat → Nat → ℝ),
          gen_id1 ≤ gen_id + as18PosCalls (k - 1) * AS18_ORACLE_LADDERS ∧
          s11.pc = BitVec.ofNat 64 (4096 + 4 * 2720) ∧
          MemExcept s s11 (AS18BkzMod al) ∧
          ABkzInv al B0 B1 MU1 D1 gen_id1 s11 ∧
          rdW s11 (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
          rdW s11 (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 (tour + 1) ∧
          S 0 = logProf44 B ∧ S (k - 1) = logProf44 B1 ∧
          (∀ t, t ≤ k - 1 → S t 0 = 0 ∧ S t k = logProf44 B0 k) ∧
          (∀ t, t < k - 1 → ∀ j, j ≤ k → (j ≤ t ∨ t + min 44 (k - t) ≤ j) → S (t + 1) j ≤ S t j) ∧
          (ok1 = true → ∀ t, t < k - 1 →
            let m := min 44 (k - t)
            S (t + 1) (t + 1) ≤ ((m : ℝ) - 1) / (m : ℝ) * S t t + (1 : ℝ) / (m : ℝ) * S t (t + m) + bkz44Clog m / 2) ∧
          (ok1 = true → k ≤ 53 →
            (bD (gramMat B1) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))))
      (fun ok1 s7 ⟨B1, MU1, D1, gen_id1, S, hgen1_le, hpc7, hmem7, hinv7, hra7, htour7, _, hS0, hSk, hS0k, hSmono, hSstep, hSpref⟩ => by
        obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := call_as18_get_base al hk1 (idx := 2753) (by omega) hpc7 dec_2753
          (pc_jal_bwd (idx := 2753) (off := 2093840) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hinv7.hregs
        have hregs8 := fpRegs_of_get_base_ab hr8 hinv7.hregs
        obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
          (idx := 2754) (rd := .x5) (addr := al.as18Base + 88) (by omega) hpc8 dec_2754
          (by rw [hx28_8, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
          hw_tour.toRead.1 hw_tour.toRead.2.1 hw_tour.toRead.2.2 (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
          (idx := 2755) (rd := .x5) (rs1 := .x5) (a := tour) (off := 1) (by omega) hpc9 dec_2755
          (by rw [hx5_9, rdW_of_mem_eq hm8]; exact htour7) (by decide) (by decide) (by decide)
        obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := s10)
          (idx := 2756) (addr := al.as18Base + 88) (by omega) hpc10 dec_2756
          (by rw [hr10 .x28 (by decide), hr9 .x28 (by decide), hx28_8,
                  show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
          hw_tour.1 hw_tour.2.1 hw_tour.2.2
        obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_j_ex (regions := regions) (s := s11)
          (idx := 2757) (target := 2720) (off := (2097004 : BitVec 21))
          (by omega) hpc11 dec_2757
          (pc_jal_bwd (idx := 2757) (off := 2097004) (target := 2720) (by decide) (by decide) (by decide) (by decide))
        have hregs12 : FPRegs al.bl.lay s12 :=
          FPRegs.of_sregs (fun r hr =>
            have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            (hr12 r).trans ((hr11 r).trans ((hr10 r hne5).trans (hr9 r hne5)))) hregs8
        have hmem12_7 : MemExcept s7 s12 (fun a => a = al.as18Base + OFF_AS18_TOUR) := fun a ha hne => by
          rw [rdW_of_mem_eq hm12, hfr11 a ha hne, rdW_of_mem_eq (hm10.trans (hm9.trans hm8))]
        have hmem12_s : MemExcept s s12 (AS18BkzMod al) :=
          ((hmem6_s.mono fun a ha => by subst ha; unfold AS18BkzMod OFF_POS; omega).trans hmem7).trans
            (hmem12_7.mono fun a ha => by subst ha; unfold AS18BkzMod AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_TOUR; omega)
        have hinv12 : ABkzInv al B0 B1 MU1 D1 gen_id1 s12 :=
          ⟨hregs12,
           by rw [hmem12_7.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw heq => by
                unfold FPLayout.slot AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                  FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
                  FPLayout.bBase FPLayout.tb OFF_AS18_TOUR at heq; omega)]
              exact hinv7.htone,
           hinv7.hsame, hinv7.inv,
           fun r c hr hc => by
             rw [hmem12_7.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by
               have hbr := (bAddr_in_bRange al.bl.lay hr hc).2
               have hbt : al.bl.lay.btmpBase ≤ al.as18Base := by
                 unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
                   FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
               unfold OFF_AS18_TOUR at heq; omega)]
             exact hinv7.hB r c hr hc,
           fun a b ha hb => by
             rw [hmem12_7.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw heq => by
               have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
               unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase OFF_AS18_TOUR at heq; omega)]
             exact hinv7.hMU a b ha hb,
           fun j hj => by
             rw [hmem12_7.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw heq => by
               have hd_hi := dAddr_le_sbEnd al.bl.lay hj
               unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase OFF_AS18_TOUR at heq; omega)]
             exact hinv7.hD j hj,
           by rw [hmem12_7 _ (as18Hdr_lt_pow64 al (by unfold OFF_AS18_GEN_ID AS18_HDR_WORDS; decide))
                (by unfold OFF_AS18_GEN_ID OFF_AS18_TOUR; omega)]; exact hinv7.hgen,
           fun t idx => by
             rw [hmem12_7 _ (slotGen_lt_pow64 al t idx)
               (by unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS OFF_AS18_TOUR; omega)]
             exact hinv7.htle t idx⟩
        exact ⟨s12, ((((r8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by decide) (by decide),
          B1, MU1, D1, gen_id1, S, hgen1_le, hpc12, hmem12_s, hinv12,
          by rw [hmem12_7 _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide))
               (by unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_RA_RUN OFF_AS18_TOUR BKZ_EXTRA_WORDS; omega)]; exact hra7,
          by rw [rdW_of_mem_eq hm12, show al.as18Base + OFF_AS18_TOUR = al.as18Base + 88 from rfl, hwr11, hx5_10],
          hS0, hSk, fun t ht => hS0k t (Nat.zero_le _) ht, fun t ht => hSmono t (Nat.zero_le _) ht,
          fun hok t ht => hSstep hok t (Nat.zero_le _) ht, fun hok hk53 => hSpref hok rfl hk53⟩)
    have hgen_eq : gen_id + as18PosCalls (k - 1) * AS18_ORACLE_LADDERS + rem * as18PosCalls (k - 1) * AS18_ORACLE_LADDERS =
        gen_id + (rem + 1) * as18PosCalls (k - 1) * AS18_ORACLE_LADDERS := by ring
    obtain ⟨comp, herr, hspec⟩ := RandSpec.bind_bool_state htour_step herr1
      (Post2 := fun ok1 _ ok2 sf =>
        ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (gen_id' : Nat),
          gen_id' ≤ gen_id + (rem + 1) * as18PosCalls (k - 1) * AS18_ORACLE_LADDERS ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 2758) ∧
          MemExcept s sf (AS18BkzMod al) ∧
          ABkzInv al B0 Bf MUf Df gen_id' sf ∧
          rdW sf (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
          (rem + 1 = 0 → Bf = B) ∧
          ((ok1 && ok2) = true → 1 ≤ rem + 1 → k ≤ 53 →
            (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
          ((ok1 && ok2) = true → 54 ≤ k → ∀ c : ℝ, 0 ≤ c →
            (∀ j, j ≤ k → logProf44 B j ≤ (j : ℝ) / (k : ℝ) * logProf44 B0 k +
              (442 / 10000 : ℝ) * gsWeight k j / 2 + tailOffset k 44 (504 / 100) j + c * gsWeight k j) →
            ∀ j, j ≤ k → logProf44 Bf j ≤ (j : ℝ) / (k : ℝ) * logProf44 B0 k +
              (442 / 10000 : ℝ) * gsWeight k j / 2 + tailOffset k 44 (504 / 100) j +
              (36 / 100 : ℝ) ^ (rem + 1) * c * gsWeight k j))
      (fun ok1 s11 ⟨B1, MU1, D1, gen_id1, S, hgen1_le, hpc11, hmem11, hinv11, hra11, htour11, hS0, hSk, hS0k, hSmono, hSstep, hSpref⟩ => by
        obtain ⟨comp2, herr2, hspec2⟩ := ih (tour + 1) gen_id1
          B1 MU1 D1 s11 (by omega) (by omega) hinv11 hpc11 hra11 htour11
        refine ⟨comp2, herr2, hspec2.weaken le_rfl le_rfl
          (fun ok2 sf ⟨Bf, MUf, Df, gen_id', hgen'_le, hpcf, hmem2, hinvf, hraf, hrem0, hpref2, hgs2⟩ =>
            ⟨Bf, MUf, Df, gen_id', by omega, hpcf, hmem11.trans hmem2, hinvf, hraf,
              fun h => by omega,
              fun hboth _ hk53 => by
                have hok1 : ok1 = true := by cases ok1 <;> simp at hboth ⊢
                have hok2 : ok2 = true := by cases ok2 <;> simp at hboth ⊢
                cases rem with
                | zero => rw [hrem0 rfl]; exact hSpref hok1 hk53
                | succ rem' => exact hpref2 hok2 (by omega) hk53,
              fun hboth hk54 c hc0 hc_bound j hj => by
                have hok1 : ok1 = true := by cases ok1 <;> simp at hboth ⊢
                have hok2 : ok2 = true := by cases ok2 <;> simp at hboth ⊢
                have hcontr := bkz_gs_sweep_contraction (k := k) (β := 44) (by decide) (by omega)
                  (mu := 442 / 10000) (D := 504 / 100) (c := c) (by norm_num) hc0 (logProf44 B0 k)
                  bkz44Clog (by have := bkz44Clog_44_le; norm_num at this ⊢; linarith) (fun m hm2 hm44 => bkz44Clog_tail_le hm2 hm44)
                  S (fun j' hj' => by rw [congrFun hS0 j']; exact hc_bound j' hj')
                  (fun t ht => (hS0k t ht).1) (fun t ht => (hS0k t ht).2)
                  (fun pos hpos j' hj' hside => hSmono pos hpos j' hj' hside)
                  (fun pos hpos => hSstep hok1 pos hpos)
                set lam : ℝ := (4 * (44 : ℝ) * ((44 : ℝ) - 1)) / ((k : ℝ) ^ 2 + 4 * (44 : ℝ) * ((44 : ℝ) - 1))
                have hlam_le : 1 - lam ≤ 36 / 100 := by
                  have h44 : 4 * (44 : ℝ) * ((44 : ℝ) - 1) = 7568 := by norm_num
                  have hlam_eq : lam = 7568 / ((k : ℝ) ^ 2 + 7568) := by dsimp only [lam]; rw [h44]
                  rw [hlam_eq]
                  have hkR : (k : ℝ) ≤ 64 := by exact_mod_cast hk64
                  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                  have hk_sq : (k : ℝ) ^ 2 ≤ 4096 := by
                    have := pow_le_pow_left₀ hk_nn hkR 2; linarith
                  have hden : (0 : ℝ) < (k : ℝ) ^ 2 + 7568 := by positivity
                  have h1 : (64 / 100 : ℝ) * ((k : ℝ) ^ 2 + 7568) ≤ 7568 := by linarith
                  have h2 : (64 / 100 : ℝ) ≤ 7568 / ((k : ℝ) ^ 2 + 7568) := (le_div_iff₀ hden).mpr h1
                  linarith
                have hB1_bound : ∀ j', j' ≤ k → logProf44 B1 j' ≤ (j' : ℝ) / (k : ℝ) * logProf44 B0 k +
                    (442 / 10000 : ℝ) * gsWeight k j' / 2 + tailOffset k 44 (504 / 100) j' +
                    ((36 / 100 : ℝ) * c) * gsWeight k j' := by
                  intro j' hj'
                  have h1 := hcontr j' hj'
                  rw [congrFun hSk j'] at h1
                  have hlam_cast : (4 * ((44 : Nat) : ℝ) * (((44 : Nat) : ℝ) - 1)) /
                      ((k : ℝ) ^ 2 + 4 * ((44 : Nat) : ℝ) * (((44 : Nat) : ℝ) - 1)) = lam := by
                    dsimp only [lam]; norm_num
                  rw [hlam_cast] at h1
                  have hw_nn : 0 ≤ gsWeight k j' := by
                    unfold gsWeight
                    have : (j' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj'
                    exact mul_nonneg (Nat.cast_nonneg j') (by linarith)
                  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_le hc0) hw_nn
                  linarith
                have hfin := hgs2 hok2 hk54 ((36 / 100 : ℝ) * c) (by positivity) hB1_bound j hj
                rw [show (36 / 100 : ℝ) ^ (rem + 1) * c * gsWeight k j =
                    (36 / 100 : ℝ) ^ rem * (36 / 100 * c) * gsWeight k j by rw [pow_succ]; ring]
                exact hfin⟩)⟩)
    have herr' : Pr{let ok ← comp}[ok = false] ≤ (((rem + 1) * as18PosCalls (k - 1) : Nat) : ENNReal) * ENNReal.ofReal (1 / 50000) := by
      refine herr.trans ?_
      rw [Nat.succ_mul, Nat.add_comm, Nat.cast_add, add_mul]
    refine ⟨comp, herr', hspec.weaken (by unfold cyAS18Tour; rw [Nat.succ_mul]; omega) (by unfold cyAS18Tour; rw [Nat.succ_mul]; omega)
      (fun ok sf ⟨ok1, s11, ok2, hok, Bf, MUf, Df, gen_id', hgen'_le, hpcf, hmemf, hinvf, hraf, hrem0, hpref, hgs⟩ =>
        ⟨Bf, MUf, Df, gen_id', hgen'_le, hpcf, hmemf, hinvf, hraf, hrem0,
          fun hokt => hpref (hok.symm.trans hokt),
          fun hokt => hgs (hok.symm.trans hokt)⟩)⟩

/-- Full certified `as18_bkz_run` subroutine (`2714..2760` → `ret`). -/
theorem run_as18_bkz_run {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hk2 : 2 ≤ k) (hk64 : k ≤ 64) {ret : Nat} (hret : ret < 2 ^ 60) {s : State}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2714))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs al.bl.lay s)
    (htone : getS s (al.bl.lay.slot 20) FP_L_W = 1)
    (hB0 : ∀ r c (hr : r < k) (hc : c < k), getS s (al.bl.lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩)
    (htable0 : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), rdW s (al.slotGenAddr t.val idx.val) = 0#64) :
    ∃ (comp : ProbComp Bool),
      ENNReal.ofReal (99 / 100) ≤ Pr{let ok ← comp}[ok = true] ∧
      RandSpec regions s (cyAS18BkzRun k) (cyAS18BkzRun k) comp
        (fun ok sf =>
          ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
            sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
            FPRegs al.bl.lay sf ∧
            MemExcept s sf (AS18BkzMod al) ∧
            SameRowLat Bf B0 ∧
            FPCholeskyInv Bf MUf Df k FP_P (339 / 250) ∧
            (∀ r c (hr : r < k) (hc : c < k), getS sf (al.bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
            (ok = true →
              (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)))) := by
  have hk1 := al.bl.lay.hk1
  have hbkz_lt := al.bl.hbkz_lt
  have has18_lt := al.has18_lt
  have hsb_bkz := sb_le_bkz_ab al.bl
  have hw_ra := al.bl.hdr_word_ok (w := 0) (by decide)
  have hw_gen := al.hdr_word_ok (show 2 < AS18_HDR_WORDS by unfold AS18_HDR_WORDS; decide)
  have hw_tour := al.hdr_word_ok (show 11 < AS18_HDR_WORDS by unfold AS18_HDR_WORDS; decide)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2714) (by omega) hpc dec_2714
    (pc_jal_bwd (idx := 2714) (off := 2092076) (target := 1445) (by decide) (by decide) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_get_base_ab hr1 hregs
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2715) (addr := al.bl.bkzBase) (by omega) hpc1 dec_2715
    (by rw [hx28_1, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; simp; rfl)
    hw_ra.1 hw_ra.2.1 hw_ra.2.2
  have hregs2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 2716) (rd := .x1) (target := lbl_fplll_run) (off := (2090156 : BitVec 21))
    (by omega) hpc2 dec_2716
    (pc_jal_bwd (idx := 2716) (off := 2090156) (target := 967) (by decide) (by decide) (by decide) (by decide))
    (by decide)
  have hregs3 := fpRegs_of_ne_ab hr3 (by simp [IsSReg]) hregs2
  have hmem3_s : MemExcept s s3 (fun a => a = al.bl.bkzBase + OFF_RA_RUN) := fun a ha hne => by
    rw [rdW_of_mem_eq hm3, hfr2 a ha (by simpa [OFF_RA_RUN] using hne), rdW_of_mem_eq hm1]
  have hrow0_192 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 192 := fun r hr =>
    (hrows0 r hr).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hphi0_192 := hadamard_lllPhi_bound_192 p B0 hdet0 hrow0_192 hk2
  have hswaps_eq : p.e_half * 192 * (k * (k - 1) / 2) = maxSwaps192 k := by
    unfold maxSwaps192; rw [hp_eh]
  rw [hswaps_eq] at hphi0_192
  obtain ⟨s4, B1, MU1, D1, r4, hpc4, hregs4, hmem4, htone4, hsame4, hinv4, _, hB4, hD4, hMU4⟩ :=
    run_fplll_run al.bl.lay p B0 hk2 (ret := 2717) (by omega) hdet0
      (fun r hr => hp_M ▸ hrow0_192 r hr) hphi0_192 hpc3 hx1_3 hregs3
      (by rw [hmem3_s.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw heq => by
            unfold FPLayout.slot BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase
              FPLayout.rBase FPLayout.dBase FPLayout.btmpBase FPLayout.bBase FPLayout.tb OFF_RA_RUN at heq; omega)]
          exact htone)
      (fun r c hr hc => by
        rw [hmem3_s.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw heq => by
          have hbr := (bAddr_in_bRange al.bl.lay hr hc).2
          have hbt : al.bl.lay.btmpBase ≤ al.bl.bkzBase := by
            unfold BkzLayout.bkzBase FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
          unfold OFF_RA_RUN at heq; omega)]
        exact hB0 r c hr hc)
  have hinv4' : FPCholeskyInv B1 MU1 D1 k FP_P (339 / 250) := hp_alpha ▸ hinv4
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := call_as18_get_base al hk1 (idx := 2717) (by omega) hpc4 dec_2717
    (pc_jal_bwd (idx := 2717) (off := 2093984) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs4
  have hregs5 := fpRegs_of_get_base_ab hr5 hregs4
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
    (idx := 2718) (addr := al.as18Base + 16) (by omega) hpc5 dec_2718
    (by rw [hx28_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hw_gen.1 hw_gen.2.1 hw_gen.2.2
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
    (idx := 2719) (addr := al.as18Base + 88) (by omega) hpc6 dec_2719
    (by rw [hr6 .x28, hx28_5, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hw_tour.1 hw_tour.2.1 hw_tour.2.2
  have hregs7 := FPRegs.of_sregs (fun r _ => (hr7 r).trans (hr6 r)) hregs5
  have hmem7_4 : MemExcept s4 s7 (fun a => a = al.as18Base + OFF_AS18_GEN_ID ∨ a = al.as18Base + OFF_AS18_TOUR) :=
    fun a ha hnot => by
      rw [hfr7 a ha (fun h => hnot (Or.inr h)), hfr6 a ha (fun h => hnot (Or.inl h)), rdW_of_mem_eq hm5]
  have hmem7_s : MemExcept s s7 (AS18BkzMod al) :=
    ((hmem3_s.mono fun a ha => by subst ha; unfold AS18BkzMod OFF_RA_RUN; omega).trans
      (hmem4.mono fun a ha => fplllMod_subset_abkz al ha)).trans
      (hmem7_4.mono fun a ha => by
        rcases ha with rfl | rfl
        · unfold AS18BkzMod AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_GEN_ID; omega
        · unfold AS18BkzMod AS18Layout.as18Base BkzLayout.bkzEnd OFF_AS18_TOUR; omega)
  have hinv7 : ABkzInv al B0 B1 MU1 D1 0 s7 :=
    ⟨hregs7,
     by rw [hmem7_4.getS_eq (slot20_lt_pow64 al.bl.lay) (fun w hw hi => by
          unfold FPLayout.slot AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
            FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase FPLayout.btmpBase
            FPLayout.bBase FPLayout.tb OFF_AS18_GEN_ID OFF_AS18_TOUR at hi
          rcases hi with h | h <;> omega)]
        exact htone4,
     hsame4, hinv4',
     fun r c hr hc => by
       rw [hmem7_4.getS_eq (al.bl.lay.bAddr_ok hr hc).lt_pow64 (fun w hw hi => by
         have hbr := (bAddr_in_bRange al.bl.lay hr hc).2
         have hbt : al.bl.lay.btmpBase ≤ al.as18Base := by
           unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase FPLayout.sbEnd
             FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase; omega
         unfold OFF_AS18_GEN_ID OFF_AS18_TOUR at hi
         rcases hi with h | h <;> omega)]
       exact hB4 r c hr hc,
     fun a b ha hb => by
       rw [hmem7_4.getS_eq (al.bl.lay.muAddr_ok ha hb).lt_pow64 (fun w hw hi => by
         have hm_hi := muAddr_le_sbEnd al.bl.lay ha hb
         unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase OFF_AS18_GEN_ID OFF_AS18_TOUR at hi
         rcases hi with h | h <;> omega)]
       exact hMU4 a b ha hb,
     fun j hj => by
       rw [hmem7_4.getS_eq (al.bl.lay.dAddr_ok hj).lt_pow64 (fun w hw hi => by
         have hd_hi := dAddr_le_sbEnd al.bl.lay hj
         unfold AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase OFF_AS18_GEN_ID OFF_AS18_TOUR at hi
         rcases hi with h | h <;> omega)]
       exact hD4 j hj,
     by rw [show al.as18Base + OFF_AS18_GEN_ID = al.as18Base + 16 from rfl,
            hfr7 _ (as18Hdr_lt_pow64 al (by unfold AS18_HDR_WORDS; decide)) (by omega), hwr6, getReg_x0],
     fun t idx => by
       have hslot_lt64 := slotGen_lt_pow64 al t idx
       rw [hmem7_4 _ hslot_lt64 (by
             unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18_HDR_WORDS
               OFF_AS18_GEN_ID OFF_AS18_TOUR
             rintro (h | h) <;> omega),
           hmem4 _ hslot_lt64 (fun h => by
             have := fplllMod_lt_bkz_ab al.bl h
             unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18Layout.as18Base
               BkzLayout.bkzEnd at *; omega),
           hmem3_s _ hslot_lt64 (by
             unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18TableBase AS18Layout.as18Base
               BkzLayout.bkzEnd OFF_RA_RUN BKZ_EXTRA_WORDS; omega),
           htable0 t idx]
       simp⟩
  have hra7 : rdW s7 (al.bl.bkzBase + OFF_RA_RUN) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem7_4 _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (by
          unfold AS18Layout.as18Base BkzLayout.bkzEnd OFF_RA_RUN OFF_AS18_GEN_ID OFF_AS18_TOUR BKZ_EXTRA_WORDS
          rintro (h | h) <;> omega),
        hmem4 _ (bkzHdr_lt_pow64 al.bl (by unfold OFF_RA_RUN BKZ_EXTRA_WORDS; decide)) (fun h => by
          have := fplllMod_lt_bkz_ab al.bl h; unfold OFF_RA_RUN at *; omega),
        rdW_of_mem_eq hm3, show al.bl.bkzBase + OFF_RA_RUN = al.bl.bkzBase from rfl, hwr2,
        hr1 .x1 (by decide) (by decide) (by decide), hx1]
  have htour7 : rdW s7 (al.as18Base + OFF_AS18_TOUR) = BitVec.ofNat 64 0 := by
    rw [show al.as18Base + OFF_AS18_TOUR = al.as18Base + 88 from rfl, hwr7, getReg_x0]
  have hr_pre : GuardedRunsLe regions s s7 (cyFPLLL k (2 * maxSwaps192 k + k) + 60) (cyFPLLL k (2 * maxSwaps192 k + k) + 60) :=
    ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo r5).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
  have hcalls_le : as18PosCalls (k - 1) ≤ 38 := by unfold as18PosCalls; split_ifs <;> omega
  have hgen_12_lt : 0 + AS18_BKZ_TOURS * as18PosCalls (k - 1) * AS18_ORACLE_LADDERS + 12 < 2 ^ 63 := by
    unfold AS18_BKZ_TOURS AS18_ORACLE_LADDERS; omega
  obtain ⟨comp, herr, htour_lp⟩ := as18_bkz_tour_loop al p B0 hp_alpha hp_M hp_eh hk2 hk64 hdet0 hrows0
    hret AS18_BKZ_TOURS 0 0 B1 MU1 D1 s7 (by decide) hgen_12_lt hinv7 hpc7 hra7 htour7
  have hfull := (hr_pre.thenRand htour_lp).thenDet (S2 := 25) (C2 := 25)
    (Post2 := fun ok sf =>
      ∃ (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (AS18BkzMod al) ∧
        SameRowLat Bf B0 ∧
        FPCholeskyInv Bf MUf Df k FP_P (339 / 250) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (al.bl.lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (ok = true →
          (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))))
    (fun ok s8 ⟨Bf, MUf, Df, _, _, hpc8, hmem8, hinv8, hra8, _, hpref8, hgs8⟩ => by
      obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := call_get_bkz_base al.bl.lay hk1 (idx := 2758) (by omega) hpc8 dec_2758
        (pc_jal_bwd (idx := 2758) (off := 2091900) (target := 1445) (by decide) (by decide) (by decide) (by decide)) hinv8.hregs
      have hregs9 := fpRegs_of_get_base_ab hr9 hinv8.hregs
      obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
        (idx := 2759) (rd := .x1) (addr := al.bl.bkzBase) (by omega) hpc9 dec_2759
        (by rw [hx28_9, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; simp; rfl)
        hw_ra.toRead.1 hw_ra.toRead.2.1 hw_ra.toRead.2.2 (by decide)
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s10)
        (idx := 2760) (target := ret) (by omega) hpc10 dec_2760
        (by rw [hx1_10, rdW_of_mem_eq hm9, show al.bl.bkzBase = al.bl.bkzBase + OFF_RA_RUN from rfl, hra8])
        (by omega)
      have hregsf : FPRegs al.bl.lay sf :=
        FPRegs.of_sregs (fun r hr =>
          have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hrf r).trans (hr10 r hne1)) hregs9
      have hmeq : sf.mem = s8.mem := hmf.trans (hm10.trans hm9)
      refine ⟨sf, ((r9.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact rf)).mono (by decide) (by decide),
        Bf, MUf, Df, hpcf, hregsf, (hmem7_s.trans hmem8).trans (MemExcept.of_mem_eq hmeq _),
        hinv8.hsame, hinv8.inv,
        fun r c hr hc => by rw [getS_of_mem_eq hmeq]; exact hinv8.hB r c hr hc,
        fun hok => ?_⟩
      by_cases hk53 : k ≤ 53
      · exact hpref8 hok (by unfold AS18_BKZ_TOURS; decide) hk53
      · have hk54 : 54 ≤ k := by omega
        have hinit := initial_lll_profile_bound44 (by omega : 44 ≤ k) hinv4'
        have hlogk : logProf44 B1 k = logProf44 B0 k := by
          unfold logProf44
          rw [bD_gram_full_eq_abkz B1, bD_gram_full_eq_abkz B0, det_sq_eq_of_sameRowLat_abkz hsame4 hdet0]
        have hprof := hgs8 hok hk54 (541 / 10000) (by norm_num)
          (fun j hj => by rw [← hlogk]; exact hinit j hj) 1 (by omega)
        exact bkz44_12tours_gamma_le hk54 hk64 hdet0 hinv8.inv.hdet hinv8.hsame hprof)
  have herr_100 : Pr{let ok ← comp}[ok = false] ≤ ENNReal.ofReal (1 / 100) := by
    refine herr.trans ?_
    have hmul : AS18_BKZ_TOURS * as18PosCalls (k - 1) ≤ 456 := by unfold AS18_BKZ_TOURS; omega
    have hnat : ((AS18_BKZ_TOURS * as18PosCalls (k - 1) : Nat) : ENNReal) ≤ ENNReal.ofReal 456 := by
      have : ((AS18_BKZ_TOURS * as18PosCalls (k - 1) : Nat) : ℝ) ≤ 456 := by exact_mod_cast hmul
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal this
    calc ((AS18_BKZ_TOURS * as18PosCalls (k - 1) : Nat) : ENNReal) * ENNReal.ofReal (1 / 50000)
        ≤ ENNReal.ofReal 456 * ENNReal.ofReal (1 / 50000) := mul_le_mul' hnat le_rfl
      _ = ENNReal.ofReal (456 * (1 / 50000)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (1 / 100) := ENNReal.ofReal_le_ofReal (by norm_num)
  have hsucc : ENNReal.ofReal (99 / 100) ≤ Pr{let ok ← comp}[ok = true] := by
    have := prEvent_true_ge_of_false_le comp (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num) herr_100
    rwa [show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num] at this
  exact ⟨comp, hsucc, hfull.weaken (by unfold cyAS18BkzRun; omega) (by unfold cyAS18BkzRun; omega) (fun _ _ h => h)⟩

private theorem alignToDword_ne_of_disj {addr : BitVec 64} {a w : Nat}
    (ha64 : a + 8 ≤ 2 ^ 64) (ha8 : a % 8 = 0) (hw : 1 ≤ w)
    (hdisj : ¬(addr.toNat < a + 8 ∧ a < addr.toNat + w)) :
    BitVec.ofNat 64 a ≠ alignToDword addr := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  unfold alignToDword at h1
  have hmask : (~~~(7#64 : BitVec 64)).toNat = 2 ^ 64 - 8 := by decide
  have hand : (addr &&& ~~~(7#64 : BitVec 64)).toNat = addr.toNat - addr.toNat % 8 := by
    have hlt := addr.isLt
    have hbit : ∀ i < 64, ((addr &&& ~~~(7#64 : BitVec 64)).toNat).testBit i = (addr.toNat - addr.toNat % 8).testBit i := by
      intro i hi
      rw [BitVec.toNat_and, Nat.testBit_and]
      have hdiv : addr.toNat - addr.toNat % 8 = 2 ^ 3 * (addr.toNat / 8) := by omega
      rw [hdiv, Nat.testBit_two_pow_mul]
      by_cases hi3 : i < 3
      · interval_cases i
        · rw [hmask, show (2 ^ 64 - 8 : Nat).testBit 0 = false by decide]; simp
        · rw [hmask, show (2 ^ 64 - 8 : Nat).testBit 1 = false by decide]; simp
        · rw [hmask, show (2 ^ 64 - 8 : Nat).testBit 2 = false by decide]; simp
      · have htrue : (2 ^ 64 - 8).testBit i = true := by
          have hsh : (2 ^ 64 - 8) = 2 ^ 3 * (2 ^ 61 - 1) := by decide
          rw [hsh, Nat.testBit_two_pow_mul]
          have hge3 : 3 ≤ i := by omega
          simp only [hge3, decide_true, Bool.true_and]
          rw [Nat.testBit_two_pow_sub_one 61 (i - 3)]
          simp [show i - 3 < 61 by omega]
        rw [hmask, htrue, Bool.and_true]
        have hge3 : 3 ≤ i := by omega
        simp only [hge3, decide_true, Bool.true_and]
        rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_div_two_pow, show i - 3 + 3 = i by omega]
    exact Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < 64
      · exact hbit i hi
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_le addr.isLt (Nat.pow_le_pow_right (by decide) (by omega))))]
  rw [hand] at h1
  omega

private theorem ordinaryStep_preserves_rdW {regions' : MemoryRegions}
    {s next : State} {instr : Instruction} {a : Nat}
    (ha64 : a + 8 ≤ 2 ^ 64) (ha8 : a % 8 = 0)
    (hnot : ∀ addr w, regions'.permits image addr w true = true → ¬(addr < a + 8 ∧ a < addr + w))
    (hallow : instructionMemoryAllowed (some regions') image s instr = true)
    (hstep : ordinaryStep s instr = some next) :
    rdW next a = rdW s a := by
  cases instr with
  | word op rd rs1 rs2 =>
    simp only [ordinaryStep, Option.some.injEq] at hstep
    subst hstep; exact rdW_of_mem_eq (mem_setPC.trans (mem_setReg _ _ _)) a
  | sraiw rd rs shift =>
    simp only [ordinaryStep, Option.some.injEq] at hstep
    subst hstep; exact rdW_of_mem_eq (mem_setPC.trans (mem_setReg _ _ _)) a
  | base op =>
    cases op with
    | ECALL | EBREAK | CSRS _ _ | LI _ _ | MV _ _ | NOP =>
      simp [ordinaryStep] at hstep
    | SB rs1 rs2 off =>
      simp only [ordinaryStep] at hstep
      split_ifs at hstep with hval
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [instructionMemoryAllowed, memAccess] at hallow
      have hne := alignToDword_ne_of_disj ha64 ha8 (by decide) (hnot _ 1 hallow)
      dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setByte, MachineState.setMem]
      simp [hne]
    | SH rs1 rs2 off =>
      simp only [ordinaryStep] at hstep
      split_ifs at hstep with hval
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [instructionMemoryAllowed, memAccess] at hallow
      have hne := alignToDword_ne_of_disj ha64 ha8 (by decide) (hnot _ 2 hallow)
      dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setHalfword, MachineState.setMem]
      simp [hne]
    | SW rs1 rs2 off =>
      simp only [ordinaryStep] at hstep
      split_ifs at hstep with hval
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [instructionMemoryAllowed, memAccess] at hallow
      have hne := alignToDword_ne_of_disj ha64 ha8 (by decide) (hnot _ 4 hallow)
      dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setWord32, MachineState.setMem]
      simp [hne]
    | SD rs1 rs2 off =>
      simp only [ordinaryStep] at hstep
      split_ifs at hstep with hval
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [instructionMemoryAllowed, memAccess] at hallow
      have hdisj := hnot (s.getReg rs1 + signExtend12 off).toNat 8 hallow
      have hne : BitVec.ofNat 64 a ≠ s.getReg rs1 + signExtend12 off := by
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
      dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
      simp [hne]
    | _ =>
      simp only [ordinaryStep] at hstep
      split_ifs at hstep with hval
      simp only [Option.some.injEq] at hstep; subst hstep
      apply rdW_of_mem_eq
      dsimp only [execInstrBr]
      try split_ifs
      all_goals first | rw [mem_setPC, mem_setReg] | exact mem_setPC

/-- Shrinking `regions.scratch` preserves `GuardedRuns` on the larger `regions` AND
guarantees that any word `[a, a + 8)` outside writable `regions'` is untouched! -/
private theorem execute_mono_regions_and_preserve {regions regions' : MemoryRegions}
    (hsub : ∀ a w st, regions'.permits image a w st = true → regions.permits image a w st = true)
    (a : Nat) (ha64 : a + 8 ≤ 2 ^ 64) (ha8 : a % 8 = 0)
    (hnot : ∀ addr w, regions'.permits image addr w true = true → ¬(addr < a + 8 ∧ a < addr + w)) :
    ∀ (steps : Nat) (s u : State) (cy : Nat),
      GuardedRuns regions' image s u steps cy →
      GuardedRuns regions image s u steps cy ∧ rdW u a = rdW s a := by
  intro steps
  induction steps with
  | zero =>
    intro s u cy hr
    have h0 := hr 0
    simp only [Nat.zero_add, execute, Execution.charge] at h0
    have hsu : s = u := congrArg Execution.state h0
    have hcy : cy = 0 := by have := congrArg Execution.cycles h0; simp at this; omega
    subst hsu; subst hcy
    exact ⟨GuardedRuns.zero regions image s, rfl⟩
  | succ steps ih =>
    intro s u cy hr
    have h0 := hr 0
    simp only [Nat.add_zero, execute, Execution.charge] at h0
    cases hfet : fetch image s with
    | none =>
      rw [hfet] at h0
      have := congrArg Execution.exit h0
      simp only [fetchFault] at this
      split_ifs at this <;> simp at this
    | some instr =>
      have hne_ec : instr ≠ .base .ECALL := by
        intro heq; subst heq; rw [hfet] at h0
        have := congrArg Execution.exit h0
        simp only [haltResult] at this
        split_ifs at this <;> simp at this
      have hstep_eq : ∀ (regs : MemoryRegions) (n : Nat),
          execute image (n + 1) s (some regs) =
            match instructionMemoryAllowed (some regs) image s instr with
            | true => match ordinaryStep s instr with
              | none => { exit := .failure, state := s, cycles := 1 }
              | some next => (execute image n next (some regs)).charge (instructionCycles instr)
            | false => { exit := .spaceViolation, state := s, cycles := 1 } := by
        intro regs n
        simp only [execute, hfet]
        cases instr with
        | word op rd rs1 rs2 => rfl
        | sraiw rd rs shift => rfl
        | base op => cases op <;> first | exact absurd rfl hne_ec | rfl
      have h0' := hr 0
      rw [Nat.add_zero, hstep_eq regions' steps] at h0'
      cases hallow : instructionMemoryAllowed (some regions') image s instr with
      | false =>
        rw [hallow] at h0'
        have := congrArg Execution.exit h0'; simp [execute, Execution.charge] at this
      | true =>
        rw [hallow] at h0'
        cases hord : ordinaryStep s instr with
        | none =>
          rw [hord] at h0'
          have := congrArg Execution.exit h0'; simp [execute, Execution.charge] at this
        | some next =>
          rw [hord] at h0'
          have hallow_big : instructionMemoryAllowed (some regions) image s instr = true := by
            cases instr with
            | word op rd rs1 rs2 => rfl
            | sraiw rd rs shift => rfl
            | base op =>
              simp only [instructionMemoryAllowed] at hallow ⊢
              cases hm : memAccess s op with
              | none => rfl
              | some p => rw [hm] at hallow; exact hsub p.1.toNat p.2.1 p.2.2 hallow
          have hcy_ge : instructionCycles instr ≤ cy := by
            have := congrArg Execution.cycles h0'; simp only [execute, Execution.charge] at this; omega
          have hsub_gr : GuardedRuns regions' image next u steps (cy - instructionCycles instr) := by
            intro fuel
            have hf := hr fuel
            rw [Nat.succ_add, hstep_eq regions' (steps + fuel), hallow, hord] at hf
            have h1 := congrArg Execution.exit hf
            have h2 := congrArg Execution.state hf
            have h3 := congrArg Execution.cycles hf
            simp only [Execution.charge] at h1 h2 h3
            cases hL : execute image (steps + fuel) next (some regions')
            cases hR : execute image fuel u (some regions')
            rw [hL, hR] at h1 h2 h3
            simp only [Execution.charge] at h1 h2 h3 ⊢
            congr 1; omega
          obtain ⟨hbig, hrd⟩ := ih next u (cy - instructionCycles instr) hsub_gr
          have hstep_rd := ordinaryStep_preserves_rdW ha64 ha8 hnot hallow hord
          refine ⟨?_, hrd.trans hstep_rd⟩
          intro fuel
          rw [Nat.succ_add, hstep_eq regions (steps + fuel), hallow_big, hord]
          dsimp only
          rw [hbig fuel, charge_add, Nat.add_sub_of_le hcy_ge]

/-- Full certified randomized AS18 BKZ-44 program entrypoint (`0` → `1321..1405` calling `2714..2760`). -/
theorem run_as18_bkz_main {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (hp_alpha : p.alpha = 339 / 250) (hp_M : p.M_sq_0 = (2 : ℚ) ^ 192) (hp_eh : p.e_half = 77)
    (hkMax : k ≤ 64) {s0 : State}
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 70)
    (hout_fit_all : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 →
      (∃ MUf Df, FPCholeskyInv Bf MUf Df k FP_P (339 / 250)) ∨ Bf = B0 →
      ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ Bf ⟨0, by have := al.bl.lay.hk1; omega⟩ c ∧
        Bf ⟨0, by have := al.bl.lay.hk1; omega⟩ c < 2 ^ (64 * outL - 1))
    (hdisj_in : regions.input.1 + regions.input.2 ≤ al.as18TableBase ∨ al.as18End ≤ regions.input.1)
    (hdisj_out : regions.output.1 + regions.output.2 ≤ al.as18TableBase ∨ al.as18End ≤ regions.output.1)
    (hscr_range : regions.scratch.1 = al.bl.lay.sb ∧ al.bl.lay.sbEnd ≤ regions.scratch.1 + regions.scratch.2)
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 al.bl.lay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 al.bl.lay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 al.bl.lay.sb)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (al.bl.lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩)
    (htable0 : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), rdW s0 (al.slotGenAddr t.val idx.val) = 0#64) :
    ∃ (comp : ProbComp Bool),
      ENNReal.ofReal (99 / 100) ≤ Pr{let ok ← comp}[ok = true] ∧
      RandSpec regions s0 (cyAS18BkzMain k inL outL) (cyAS18BkzMain k inL outL) comp
        (fun ok sf =>
          ∃ (Bf : Fin k → Fin k → Int),
            fetch image sf = some (.base .ECALL) ∧
            sf.getReg .x5 = 1#64 ∧
            sf.getReg .x10 = 0#64 ∧
            SameRowLat Bf B0 ∧
            (Matrix.of Bf).det ≠ 0 ∧
            (ok = true →
              (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
            (∀ c (hc : c < k), getS sf (al.bl.lay.outBase + 8 * (c * outL)) outL = Bf ⟨0, by have := al.bl.lay.hk1; omega⟩ ⟨c, hc⟩)) := by
  have hk1 := al.bl.lay.hk1
  have hsb_lt := al.bl.lay.sb_lt_pow64
  let regions' : MemoryRegions := { regions with scratch := (al.bl.lay.sb, al.bl.lay.sbEnd - al.bl.lay.sb) }
  have hsb_le_end : al.bl.lay.sb ≤ al.bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase FPLayout.bBase FPLayout.tb; omega
  have hsub_reg : ∀ a w st, regions'.permits image a w st = true → regions.permits image a w st = true := by
    intro a w st h
    simp only [MemoryRegions.permits, regions', regionContains, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr h
  have hsb_total_eq : al.bl.lay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP +
      3 * k * FP_L_W + k * (k - 1) / 2 * FP_L_MU) = al.bl.lay.sbEnd := by
    unfold FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase FPLayout.dBase
      FPLayout.btmpBase FPLayout.bBase FPLayout.bStride FPLayout.tb; ring
  let lay' : FPLayout regions' k inL outL :=
    { al.bl.lay with
      hin_ok := ⟨al.bl.lay.hin_ok.1, al.bl.lay.hin_ok.2.1, fun i hi => by
        have hp := al.bl.lay.hin_ok.2.2 i hi
        have hdisj_scr : al.bl.lay.inBase + 8 + 8 * i + 8 ≤ al.bl.lay.sb := by
          have := al.bl.lay.hin_sb; omega
        simp only [MemoryRegions.permits, regions', regionContains, Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
        rcases hp with ((hp | hp) | hp) | hp
        · exact Or.inl (Or.inl (Or.inl hp))
        · exact Or.inl (Or.inl (Or.inr hp))
        · omega
        · exact Or.inr hp⟩
      hout_ok := ⟨al.bl.lay.hout_ok.1, al.bl.lay.hout_ok.2.1, fun i hi => by
        have hp := al.bl.lay.hout_ok.2.2 i hi
        have hdisj_scr : al.bl.lay.outBase + 8 * i + 8 ≤ al.bl.lay.sb := by
          have := al.bl.lay.hout_sb; omega
        simp only [MemoryRegions.permits, regions', regionContains, Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
        rcases hp with ((hp | hp) | hp) | hp
        · exact Or.inl (Or.inl (Or.inl hp))
        · exact Or.inl (Or.inl (Or.inr hp))
        · omega
        · exact Or.inr hp⟩
      hsb_ok := ⟨al.bl.lay.hsb_ok.1, al.bl.lay.hsb_ok.2.1, fun i hi => by
        simp only [MemoryRegions.permits, regions', regionContains, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (Or.inr ⟨by omega, by omega⟩)⟩ }
  obtain ⟨u2, ru2', hpcu2, hregs_u2', hx5_u2, h104_u2, h120_u2, htone_u2, hB0_u2⟩ :=
    run_fplll_prologue lay' p B0 hpc hx10 hx11 hx12 hx13 hx14 hx15 hin_mem
  have hregs_u2 : FPRegs al.bl.lay u2 :=
    ⟨hregs_u2'.1, hregs_u2'.2, hregs_u2'.3, hregs_u2'.4, hregs_u2'.5, hregs_u2'.6,
     hregs_u2'.7, hregs_u2'.8, hregs_u2'.9, hregs_u2'.10, hregs_u2'.11, hregs_u2'.12⟩
  obtain ⟨st_u2, cy_u2, hst_u2, hcy_u2, r_u2'⟩ := ru2'
  have hslot_lt64 : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), al.slotGenAddr t.val idx.val + 8 ≤ 2 ^ 64 := fun t idx => by
    have h := (al.slotGen_word_ok t.isLt idx.isLt).1; unfold MEMORY_BYTES at h; omega
  have hslot_not : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)) addr w,
      regions'.permits image addr w true = true →
      ¬(addr < al.slotGenAddr t.val idx.val + 8 ∧ al.slotGenAddr t.val idx.val < addr + w) := by
    intro t idx addr w hp
    have hge_tab : al.as18TableBase ≤ al.slotGenAddr t.val idx.val := by
      unfold AS18Layout.slotGenAddr AS18Layout.slotAddr; omega
    have hlt_end : al.slotGenAddr t.val idx.val + 8 ≤ al.as18End := by
      unfold AS18Layout.slotGenAddr AS18Layout.slotAddr AS18Layout.as18End AS18Layout.as18TableBase
        AS18_EXTRA_WORDS AS18_TABLE_WORDS
      have hlin : (t.val * 2 ^ AS18_BETA + idx.val) * AS18_SLOT_WORDS + 1 ≤ AS18_T * 2 ^ AS18_BETA * AS18_SLOT_WORDS := by
        have h1 : t.val * 2 ^ AS18_BETA + idx.val < AS18_T * 2 ^ AS18_BETA := by
          have h2 : (t.val + 1) * 2 ^ AS18_BETA ≤ AS18_T * 2 ^ AS18_BETA := Nat.mul_le_mul_right _ t.isLt
          rw [Nat.add_mul, one_mul] at h2; omega
        have h3 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < AS18_SLOT_WORDS by unfold AS18_SLOT_WORDS; decide)
        omega
      omega
    have hsb_lt_tab : al.bl.lay.sbEnd ≤ al.as18TableBase := by
      unfold AS18Layout.as18TableBase AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase; omega
    simp only [MemoryRegions.permits, regions', regionContains, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_true, Bool.false_and] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · omega
    · omega
    · omega
    · exact absurd hp (by decide)
  have hlift_u2 : GuardedRuns regions image s0 u2 st_u2 cy_u2 :=
    (execute_mono_regions_and_preserve hsub_reg (al.slotGenAddr 0 0)
      (hslot_lt64 ⟨0, by unfold AS18_T; decide⟩ ⟨0, by unfold AS18_BETA; decide⟩)
      (al.slotGen_word_ok (by unfold AS18_T; decide) (by unfold AS18_BETA; decide)).2.1
      (hslot_not ⟨0, by unfold AS18_T; decide⟩ ⟨0, by unfold AS18_BETA; decide⟩) st_u2 s0 u2 cy_u2 r_u2').1
  have ru2 : GuardedRunsLe regions s0 u2
      (44 + (6 * FP_L_W + 7) + k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))))
      (44 + (6 * FP_L_W + 7) + k * (15 + k * (30 + (7 + 9 * max inL FP_L_B)))) :=
    ⟨st_u2, cy_u2, hst_u2, hcy_u2, hlift_u2⟩
  have htable_u2 : ∀ (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)), rdW u2 (al.slotGenAddr t.val idx.val) = 0#64 := fun t idx => by
    rw [(execute_mono_regions_and_preserve hsub_reg (al.slotGenAddr t.val idx.val)
          (hslot_lt64 t idx) (al.slotGen_word_ok t.isLt idx.isLt).2.1 (hslot_not t idx) st_u2 s0 u2 cy_u2 r_u2').2]
    exact htable0 t idx
  have hmid : ∃ (comp : ProbComp Bool),
      ENNReal.ofReal (99 / 100) ≤ Pr{let ok ← comp}[ok = true] ∧
      RandSpec regions u2 (2 + cyAS18BkzRun k) (2 + cyAS18BkzRun k) comp
        (fun ok v1 =>
          ∃ (Bf : Fin k → Fin k → Int),
            v1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_start) ∧
            FPRegs al.bl.lay v1 ∧
            rdW v1 (al.bl.lay.sb + 104) = BitVec.ofNat 64 outL ∧
            rdW v1 (al.bl.lay.sb + 120) = BitVec.ofNat 64 al.bl.lay.outBase ∧
            SameRowLat Bf B0 ∧
            (Matrix.of Bf).det ≠ 0 ∧
            ((∃ MUf Df, FPCholeskyInv Bf MUf Df k FP_P (339 / 250)) ∨ Bf = B0) ∧
            (ok = true →
              (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
            (∀ c (hc : c < k), getS v1 (al.bl.lay.bAddr 0 c) FP_L_B = Bf ⟨0, by omega⟩ ⟨c, hc⟩)) := by
    by_cases hk2 : k < 2
    · have hk_eq1 : k = 1 := by omega
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1385) (by omega) hpcu2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hregs_u2.hx8, hx5_u2, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              bv64_slt_true_ab hk2 (by decide), hpcu2]
            simp only [↓reduceIte]
            exact congrArg u2.setPC (pc_branch_fwd (idx := 1383) (off := 8) (target := 1385) (by decide) (by decide)))
      have hbD1_k1 : (bD (gramMat B0) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
        have h1 : bD (gramMat B0) 1 = (Matrix.of B0).det ^ 2 := by
          conv_lhs => rw [← hk_eq1]
          exact bD_gram_full_eq_abkz B0
        have hkR : (k : ℝ) = 1 := by exact_mod_cast hk_eq1
        rw [h1, hkR]
        have hcast : (((Matrix.of B0).det ^ 2 : Int) : ℝ) = (|(Matrix.of B0).det| : ℝ) ^ 2 := by
          push_cast; rw [sq_abs]
        rw [hcast, show (2 : ℝ) / (1 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
      refine ⟨pure true, by simp [ENNReal.ofReal_le_one, show (99 / 100 : ℝ) ≤ 1 by norm_num], RandSpec.of_det ((GuardedRunsLe.of_exact rv1).mono (by omega) (by omega))
        ⟨B0, hpcv1, FPRegs.of_sregs (fun r _ => hrv1 r) hregs_u2,
          by rw [rdW_of_mem_eq hmv1]; exact h104_u2,
          by rw [rdW_of_mem_eq hmv1]; exact h120_u2,
          sameRowLat_refl B0, hdet0, Or.inr rfl, fun _ => hbD1_k1,
          fun c hc => by rw [getS_of_mem_eq hmv1]; exact hB0_u2 0 c (by omega) hc⟩⟩
    · have hk2' : 2 ≤ k := by omega
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 1383) (target := 1384) (by omega) hpcu2 dec_1383 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hregs_u2.hx8, hx5_u2, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
              bv64_slt_false_ab hk2' (by omega), hpcu2]
            simp only [Bool.false_eq_true, ite_false, pc_add4])
      have hregs_u3 := FPRegs.of_sregs (fun r _ => hru3 r) hregs_u2
      obtain ⟨u4, ru4, hpcu4, hmu4, hx1_u4, hru4⟩ := step_jal_ex (regions := regions) (s := u3)
        (idx := 1384) (target := 2714) (rd := .x1) (off := (5320 : BitVec 21))
        (by omega) hpcu3 dec_1384
        (pc_jal_fwd (idx := 1384) (off := 5320) (target := 2714) (by decide) (by decide)) (by decide)
      have hregs_u4 := fpRegs_of_ne_ab hru4 (by simp [IsSReg]) hregs_u3
      have hmeq4_2 : u4.mem = u2.mem := hmu4.trans hmu3
      obtain ⟨comp, hsucc, hbkz⟩ := run_as18_bkz_run al p B0 hp_alpha hp_M hp_eh hk2' hkMax (ret := 1385) (by omega)
        hdet0 hrows0 hpcu4 hx1_u4 hregs_u4
        (by rw [getS_of_mem_eq hmeq4_2]; exact htone_u2)
        (fun r c hr hc => by rw [getS_of_mem_eq hmeq4_2]; exact hB0_u2 r c hr hc)
        (fun t idx => by rw [rdW_of_mem_eq hmeq4_2]; exact htable_u2 t idx)
      have hr24 : GuardedRunsLe regions u2 u4 2 2 :=
        ((GuardedRunsLe.of_exact ru3).thenDo (GuardedRunsLe.of_exact ru4)).mono le_rfl le_rfl
      refine ⟨comp, hsucc, (hr24.thenRand hbkz).weaken le_rfl le_rfl
        (fun ok v1 ⟨Bf, MUf, Df, hpcv1, hregs_v1, hmem_v1, hlatf, hinvf, hBv1, hgood⟩ =>
          ⟨Bf, hpcv1, hregs_v1,
            by rw [hmem_v1 _ (by omega) (fun h => h.1 rfl), rdW_of_mem_eq hmeq4_2]; exact h104_u2,
            by rw [hmem_v1 _ (by omega) (fun h => h.2 rfl), rdW_of_mem_eq hmeq4_2]; exact h120_u2,
            hlatf, hinvf.hdet, Or.inl ⟨MUf, Df, hinvf⟩, hgood, fun c hc => hBv1 0 c (by omega) hc⟩)⟩
  obtain ⟨comp, hsucc, hmid_spec⟩ := hmid
  have hfull := (ru2.thenRand hmid_spec).thenDet
    (S2 := 8 + k * (20 + (7 + 9 * max FP_L_B outL)))
    (C2 := 8 + k * (20 + (7 + 9 * max FP_L_B outL)))
    (Post2 := fun ok sf =>
      ∃ (Bf : Fin k → Fin k → Int),
        fetch image sf = some (.base .ECALL) ∧
        sf.getReg .x5 = 1#64 ∧
        sf.getReg .x10 = 0#64 ∧
        SameRowLat Bf B0 ∧
        (Matrix.of Bf).det ≠ 0 ∧
        (ok = true →
          (bD (gramMat Bf) 1 : ℝ) ≤ (103 / 20 : ℝ) ^ 2 * (|(Matrix.of B0).det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) ∧
        (∀ c (hc : c < k), getS sf (al.bl.lay.outBase + 8 * (c * outL)) outL = Bf ⟨0, by omega⟩ ⟨c, hc⟩))
    (fun ok v1 ⟨Bf, hpcv1, hregs_v1, h104_v1, h120_v1, hlatf, hdetf, hcase, hgood, hBf0⟩ => by
      obtain ⟨sf, repi, hfetch, hx5, hx10, hout⟩ :=
        run_fplll_epilogue al.bl.lay p (Bf ⟨0, by omega⟩) (hout_fit_all Bf hlatf hcase)
          hpcv1 hregs_v1 h104_v1 h120_v1 hBf0
      exact ⟨sf, repi, Bf, hfetch, hx5, hx10, hlatf, hdetf, hgood, hout⟩)
  exact ⟨comp, hsucc, hfull.weaken (by unfold cyAS18BkzMain; omega) (by unfold cyAS18BkzMain; omega) (fun _ _ h => h)⟩

end HermiteSVP.Gen
