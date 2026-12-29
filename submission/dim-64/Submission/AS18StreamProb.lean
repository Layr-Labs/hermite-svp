import Submission.AS18RealBridge
import Submission.GenAS18OraclePre

/-!
# Streaming Coset-Table Equivalence & Multi-Level AS18 Hit Probability (`AS18StreamProb`)

Bridges the pure deterministic `oraclePush` / `oracleLadder` / `oracleLadders` model
from `GenAS18OraclePre` to the real-matrix AS18 Lemma 6 & Banaszczyk hit-probability
theorems from `AS18RealBridge`:

1. **`cosetIdx_eq_iff`**: `cosetIdx m x = cosetIdx m y ↔ parityCoset x = parityCoset y`.
2. **`oraclePush_inv`**: Deterministic monotonicity & incumbent validity invariant
   (`st.found = true → st.bestC ≠ 0 ∧ as18ProjNorm st.bestC = st.bestNorm`).
3. **`levelStream` & `oraclePush_fold_le_of_mem_iterLevelStream`**: Depth-first
   `oraclePush` folded over a sample list `xs` checks every nonzero `diff` produced
   at every level `t < AS18_T` of breadth-first `iterLevelStream t xs`.
4. **`cosetProdPmf` & `iterLevelStream_miss_prob_le`**: Exact multi-level induction
   using `as18_lemma6_uncond_R`, `cosetMassR_sq_eq_sum`, and `as18_exact_svp_hit_prob_R`,
   proving miss probability `≤ (1 - p_hit)^(levelPairsLB m N t)` conditioned on ANY
   input coset sequence `cs : Fin N → (Fin m → Bool)`.
5. **`oracleLadder_hit_prob_ge` & `oracleLadders_hit_prob_ge_of_ladder`**:
   L1 transfer from `K` i.i.d. ideal `D_{Λ, s0}` draws to `rv64KleinSample`, yielding
   `Pr[bestNorm ≤ as18ProjNorm (±v*)] ≥ 1 - K * ε_klein - exp(-p_hit * levelPairsLB m K t)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace HermiteSVP.AS18

open scoped BigOperators ENNReal
open HermiteSVP.Gen

-- =====================================================================
-- 1. `cosetIdx` Bijection with `parityCoset` & Deterministic Invariants
-- =====================================================================

/-- Bit-sum bijection: `cosetIdx m x = cosetIdx m y ↔ parityCoset x = parityCoset y`. -/
theorem cosetIdx_eq_iff {m : Nat} (x y : Fin m → Int) :
    cosetIdx m x = cosetIdx m y ↔ parityCoset x = parityCoset y := by
  constructor
  · intro heq
    funext u
    have hbit : ∀ (k : Nat) (f : Fin k → Bool) (i : Fin k),
        ((∑ j : Fin k, if f j then 2 ^ j.val else 0) / 2 ^ i.val) % 2 = if f i then 1 else 0 := by
      intro k f i
      induction k with
      | zero => exact Fin.elim0 i
      | succ k ih =>
        rw [Fin.sum_univ_succ]
        have hsum_even : ∑ j : Fin k, (if f j.succ then 2 ^ (j.val + 1) else 0) =
            2 * ∑ j : Fin k, (if f j.succ then 2 ^ j.val else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> [rw [pow_succ']; simp]
        simp only [Fin.val_succ]
        rw [hsum_even]
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, pow_zero, Nat.div_one]
          cases f 0 <;> simp <;> omega
        | succ i' =>
          simp only [Fin.val_succ, Fin.val_zero, pow_zero, pow_succ']
          rw [← Nat.div_div_eq_div_mul]
          have hdiv2 : ((if f 0 = true then 1 else 0) + 2 * ∑ j : Fin k, if f j.succ = true then 2 ^ j.val else 0) / 2 =
              ∑ j : Fin k, if f j.succ = true then 2 ^ j.val else 0 := by
            cases f 0 <;> simp <;> omega
          rw [hdiv2]
          exact ih (fun j => f j.succ) i'
    have hrew : ∀ z : Fin m → Int,
        cosetIdx m z = ∑ j : Fin m, if parityCoset z j then 2 ^ j.val else 0 := fun z => by
      unfold cosetIdx parityCoset
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : z j % 2 = 0 <;> simp [h]
    rw [hrew x, hrew y] at heq
    have hx := hbit m (parityCoset x) u
    have hy := hbit m (parityCoset y) u
    rw [heq] at hx
    rw [hx] at hy
    cases hx' : parityCoset x u <;> cases hy' : parityCoset y u <;> simp [hx', hy'] at hy ⊢
  · intro h
    unfold cosetIdx
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu := congrFun h u
    unfold parityCoset at hu
    by_cases hx : x u % 2 = 0 <;> by_cases hy : y u % 2 = 0 <;> simp [hx, hy] at hu ⊢

/-- Deterministic invariant of `OracleState m`: whenever `found = true`, `bestC` is nonzero
and its `as18ProjNorm` equals `bestNorm` (which is `< initNorm`). -/
def OracleNormInv (D : Nat → Int) (MU : Nat → Nat → Int) (pos m : Nat) (initNorm : Int)
    (st : OracleState m) : Prop :=
  st.bestNorm ≤ initNorm ∧
  (st.found = false → st.bestNorm = initNorm) ∧
  (st.found = true → (∃ u : Fin m, st.bestC u ≠ 0) ∧
    as18ProjNorm MU D pos m st.bestC = st.bestNorm ∧ st.bestNorm < initNorm)

theorem oraclePush_normInv (D : Nat → Int) (MU : Nat → Nat → Int) (pos m : Nat)
    (hm : m ≤ AS18_BETA) (initNorm : Int) :
    ∀ (rem : Nat) (st : OracleState m) (cur : Fin m → Int),
      OracleNormInv D MU pos m initNorm st →
      OracleNormInv D MU pos m initNorm (oraclePush D MU pos m hm rem st cur) ∧
        (oraclePush D MU pos m hm rem st cur).bestNorm ≤ st.bestNorm := by
  intro rem
  induction rem with
  | zero => intro st _ h; exact ⟨h, le_rfl⟩
  | succ rem ih =>
    intro st cur hinv
    unfold oraclePush
    dsimp only
    split_ifs with hlvl
    · have hcidx : cosetIdx m cur < 2 ^ AS18_BETA :=
        lt_of_lt_of_le (cosetIdx_lt cur) (Nat.pow_le_pow_right (by decide) hm)
      cases hslot : st.table ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ with
      | none => exact ⟨hinv, le_rfl⟩
      | some slot =>
        dsimp only
        have hst2_inv : OracleNormInv D MU pos m initNorm
            (if (∃ u : Fin m, (slot u - cur u) / 2 ≠ 0) ∧
                as18ProjNorm MU D pos m (fun u => (slot u - cur u) / 2) < st.bestNorm then
              { st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ none with
                found := true,
                bestNorm := as18ProjNorm MU D pos m (fun u => (slot u - cur u) / 2),
                bestC := fun u => (slot u - cur u) / 2 }
            else st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ none) ∧
            (if (∃ u : Fin m, (slot u - cur u) / 2 ≠ 0) ∧
                as18ProjNorm MU D pos m (fun u => (slot u - cur u) / 2) < st.bestNorm then
              { st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ none with
                found := true,
                bestNorm := as18ProjNorm MU D pos m (fun u => (slot u - cur u) / 2),
                bestC := fun u => (slot u - cur u) / 2 }
            else st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ none).bestNorm ≤ st.bestNorm := by
          split_ifs with hcond
          · refine ⟨⟨le_trans (le_of_lt hcond.2) hinv.1, (fun hf => by cases hf),
              fun _ => ⟨hcond.1, rfl, lt_of_lt_of_le hcond.2 hinv.1⟩⟩, le_of_lt hcond.2⟩
          · exact ⟨hinv, le_rfl⟩
        obtain ⟨h1, h2⟩ := ih _ _ hst2_inv.1
        exact ⟨h1, le_trans h2 hst2_inv.2⟩
    · exact ⟨hinv, le_rfl⟩

-- =====================================================================
-- 2. Breadth-First `levelStream` & Equivalence with Depth-First `oraclePush`
-- =====================================================================

/-- One-level streaming coset table state: maps each coset `c : Fin m → Bool` to an
optional waiting vector, plus accumulated `(diffs, avgs)` in FIFO order. -/
structure LevelState (m : Nat) where
  slot : (Fin m → Bool) → Option (Fin m → Int)
  diffs : List (Fin m → Int)
  avgs : List (Fin m → Int)

def LevelState.empty (m : Nat) : LevelState m :=
  { slot := fun _ => none, diffs := [], avgs := [] }

/-- Push one vector `x` into a single-level table. -/
def levelStep {m : Nat} (ls : LevelState m) (x : Fin m → Int) : LevelState m :=
  let c := parityCoset x
  match ls.slot c with
  | none => { ls with slot := fun c' => if c' = c then some x else ls.slot c' }
  | some s =>
      let diff : Fin m → Int := fun u => (s u - x u) / 2
      let avg  : Fin m → Int := fun u => (s u + x u) / 2
      { slot := fun c' => if c' = c then none else ls.slot c'
        diffs := ls.diffs ++ [diff]
        avgs := ls.avgs ++ [avg] }

/-- Run one level of streaming coset pairing over a list `xs`. -/
def levelStream {m : Nat} (xs : List (Fin m → Int)) : LevelState m :=
  xs.foldl levelStep (LevelState.empty m)

/-- Multi-level breadth-first streaming: `iterLevelStream t xs` is the `LevelState` at level `t`. -/
def iterLevelStream {m : Nat} : Nat → List (Fin m → Int) → LevelState m
  | 0, xs => levelStream xs
  | t + 1, xs => levelStream (iterLevelStream t xs).avgs

/-- Exact number of occupied slots in a `LevelState m`. -/
def LevelState.occCount {m : Nat} (ls : LevelState m) : Nat :=
  (Finset.univ.filter fun c : Fin m → Bool => (ls.slot c).isSome).card

theorem levelStep_inv {m : Nat} (ls : LevelState m) (x : Fin m → Int) :
    (levelStep ls x).diffs.length = ls.diffs.length + ((levelStep ls x).avgs.length - ls.avgs.length) ∧
    2 * (levelStep ls x).avgs.length + (levelStep ls x).occCount =
      2 * ls.avgs.length + ls.occCount + 1 := by
  cases hs : ls.slot (parityCoset x) with
  | none =>
    simp only [levelStep, LevelState.occCount, hs]
    refine ⟨by omega, ?_⟩
    have hfilt : (Finset.univ.filter fun c' : Fin m → Bool =>
        (if c' = parityCoset x then some x else ls.slot c').isSome) =
        insert (parityCoset x) (Finset.univ.filter fun c' : Fin m → Bool => (ls.slot c').isSome) := by
      ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : c' = parityCoset x <;> simp [h]
    have hnot : parityCoset x ∉ Finset.univ.filter (fun c' : Fin m → Bool => (ls.slot c').isSome) := by
      simp [hs]
    rw [hfilt, Finset.card_insert_of_notMem hnot]; omega
  | some s =>
    simp only [levelStep, LevelState.occCount, hs]
    refine ⟨by simp, ?_⟩
    have hfilt : (Finset.univ.filter fun c' : Fin m → Bool =>
        (if c' = parityCoset x then none else ls.slot c').isSome) =
        (Finset.univ.filter fun c' : Fin m → Bool => (ls.slot c').isSome).erase (parityCoset x) := by
      ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases h : c' = parityCoset x <;> simp [h]
    have hmem : parityCoset x ∈ Finset.univ.filter (fun c' : Fin m → Bool => (ls.slot c').isSome) := by
      simp [hs]
    rw [hfilt, Finset.card_erase_of_mem hmem, List.length_append, List.length_singleton]
    have hpos : 1 ≤ (Finset.univ.filter fun c' : Fin m → Bool => (ls.slot c').isSome).card :=
      Finset.card_pos.mpr ⟨parityCoset x, hmem⟩
    omega

theorem levelStream_conservation {m : Nat} (xs : List (Fin m → Int)) :
    (levelStream xs).diffs.length = (levelStream xs).avgs.length ∧
    2 * (levelStream xs).avgs.length + (levelStream xs).occCount = xs.length ∧
    (levelStream xs).occCount ≤ 2 ^ m := by
  have hfold : ∀ (l : List (Fin m → Int)) (ls : LevelState m),
      ls.diffs.length = ls.avgs.length →
      (l.foldl levelStep ls).diffs.length = (l.foldl levelStep ls).avgs.length ∧
      2 * (l.foldl levelStep ls).avgs.length + (l.foldl levelStep ls).occCount =
        2 * ls.avgs.length + ls.occCount + l.length := by
    intro l
    induction l with
    | nil => intro ls h; exact ⟨h, by simp⟩
    | cons x l ih =>
      intro ls h
      simp only [List.foldl_cons, List.length_cons]
      have hs := levelStep_inv ls x
      have h1 : (levelStep ls x).diffs.length = (levelStep ls x).avgs.length := by
        have hle : ls.avgs.length ≤ (levelStep ls x).avgs.length := by
          unfold levelStep; dsimp only; split <;> simp
        omega
      obtain ⟨hd, hc⟩ := ih (levelStep ls x) h1
      exact ⟨hd, by omega⟩
  have h0 : (LevelState.empty m).occCount = 0 := by
    unfold LevelState.empty LevelState.occCount; simp
  obtain ⟨hd, hc⟩ := hfold xs (LevelState.empty m) rfl
  refine ⟨hd, by rw [h0] at hc; simpa [levelStream, LevelState.empty] using hc, ?_⟩
  unfold LevelState.occCount
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ m := by simp [Fintype.card_pi, Fintype.card_bool]

/-- Deterministic lower bound on the number of pairs produced at level `t` from `N` inputs. -/
def levelPairsLB (m : Nat) : Nat → Nat → Nat
  | N, 0 => (N - 2 ^ m) / 2
  | N, t + 1 => levelPairsLB m ((N - 2 ^ m) / 2) t

theorem levelPairsLB_mono {m N1 N2 : Nat} (h : N1 ≤ N2) :
    ∀ t, levelPairsLB m N1 t ≤ levelPairsLB m N2 t := by
  intro t
  induction t generalizing N1 N2 with
  | zero => exact Nat.div_le_div_right (Nat.sub_le_sub_right h _)
  | succ t ih => exact ih (Nat.div_le_div_right (Nat.sub_le_sub_right h _))

theorem iterLevelStream_len_ge {m : Nat} (xs : List (Fin m → Int)) :
    ∀ t : Nat, levelPairsLB m xs.length t ≤ (iterLevelStream t xs).avgs.length ∧
      (iterLevelStream t xs).diffs.length = (iterLevelStream t xs).avgs.length := by
  intro t
  induction t generalizing xs with
  | zero =>
    obtain ⟨hd, hc, hocc⟩ := levelStream_conservation xs
    exact ⟨by unfold levelPairsLB iterLevelStream; exact streaming_level_pairs_ge hc hocc, hd⟩
  | succ t ih =>
    obtain ⟨hd0, hc0, hocc0⟩ := levelStream_conservation xs
    have h0 : (xs.length - 2 ^ m) / 2 ≤ (levelStream xs).avgs.length := by omega
    have hstep : ∀ (k : Nat) (ys : List (Fin m → Int)),
        iterLevelStream (k + 1) ys = iterLevelStream k (levelStream ys).avgs := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk => intro ys; unfold iterLevelStream; rw [ihk ys]
    rw [hstep t xs]
    obtain ⟨hle, hdeq⟩ := ih (levelStream xs).avgs
    exact ⟨le_trans (levelPairsLB_mono h0 t) hle, hdeq⟩

/-- **Depth-First = Breadth-First Equivalence**:
Folding `oraclePush` over a list `xs` from an empty table `st0` maintains the EXACT
same slot contents at every level `t < AS18_T` as `iterLevelStream t xs`, and ensures
`st.bestNorm ≤ as18ProjNorm MU D pos m d` for EVERY nonzero `d ∈ (iterLevelStream t xs).diffs`! -/
private theorem cosetBits_lt {m : Nat} (c : Fin m → Bool) :
    (∑ u : Fin m, if c u then 2 ^ u.val else 0) < 2 ^ m := by
  have h := cosetIdx_lt (fun u : Fin m => if c u then (1 : Int) else 0)
  have heq : cosetIdx m (fun u : Fin m => if c u then (1 : Int) else 0) =
      ∑ u : Fin m, if c u then 2 ^ u.val else 0 := by
    unfold cosetIdx
    refine Finset.sum_congr rfl fun u _ => by cases hcu : c u <;> simp [hcu]
  omega

theorem oraclePush_fold_equiv_iterLevelStream
    (D : Nat → Int) (MU : Nat → Nat → Int) (pos m : Nat) (hm : m ≤ AS18_BETA)
    (st0 : OracleState m) (hempty : ∀ t idx, st0.table t idx = none) :
    ∀ (xs : List (Fin m → Int)),
      let st := xs.foldl (oraclePush D MU pos m hm AS18_T) st0
      (∀ (t : Fin AS18_T) (c : Fin m → Bool),
        let idx : Fin (2 ^ AS18_BETA) := ⟨∑ u : Fin m, if c u then 2 ^ u.val else 0, by
          exact lt_of_lt_of_le (cosetBits_lt c) (Nat.pow_le_pow_right (by decide) hm)⟩
        st.table t idx = (iterLevelStream t.val xs).slot c) ∧
      (∀ (t : Fin AS18_T) (d : Fin m → Int),
        d ∈ (iterLevelStream t.val xs).diffs → (∃ u : Fin m, d u ≠ 0) →
        st.bestNorm ≤ as18ProjNorm MU D pos m d) := by
  -- Prove by reverse induction on `xs` (snoc) using the exact single-push lemma!
  have hcoset_eq : ∀ (x : Fin m → Int),
      cosetIdx m x = ∑ u : Fin m, if parityCoset x u then 2 ^ u.val else 0 := fun x => by
    unfold cosetIdx parityCoset
    refine Finset.sum_congr rfl fun u _ => by by_cases h : x u % 2 = 0 <;> simp [h]
  have hcoset_inj : ∀ (c1 c2 : Fin m → Bool),
      (∑ u : Fin m, if c1 u then 2 ^ u.val else 0) =
      (∑ u : Fin m, if c2 u then 2 ^ u.val else 0) → c1 = c2 := fun c1 c2 h => by
    let x1 : Fin m → Int := fun u => if c1 u then 1 else 0
    let x2 : Fin m → Int := fun u => if c2 u then 1 else 0
    have h1 : parityCoset x1 = c1 := by funext u; unfold parityCoset x1; cases c1 u <;> simp
    have h2 : parityCoset x2 = c2 := by funext u; unfold parityCoset x2; cases c2 u <;> simp
    rw [← h1, ← h2, ← cosetIdx_eq_iff, hcoset_eq, hcoset_eq, h1, h2]; exact h
  -- Helper: appending `x` to `xs` updates `iterLevelStream` identically to `oraclePush`!
  have hpush : ∀ (rem : Nat) (st : OracleState m) (cur : Fin m → Int)
      (ls : Fin AS18_T → LevelState m),
      (∀ (t : Fin AS18_T) (c : Fin m → Bool),
        let idx : Fin (2 ^ AS18_BETA) := ⟨∑ u : Fin m, if c u then 2 ^ u.val else 0, by
          exact lt_of_lt_of_le (cosetBits_lt c) (Nat.pow_le_pow_right (by decide) hm)⟩
        st.table t idx = (ls t).slot c) →
      (∀ (t : Fin AS18_T) (d : Fin m → Int),
        d ∈ (ls t).diffs → (∃ u : Fin m, d u ≠ 0) →
        st.bestNorm ≤ as18ProjNorm MU D pos m d) →
      rem ≤ AS18_T →
      ∃ ls' : Fin AS18_T → LevelState m,
        (∀ t : Fin AS18_T, t.val < AS18_T - rem → ls' t = ls t) ∧
        (∀ t : Fin AS18_T, t.val = AS18_T - rem → ls' t = levelStep (ls t) cur) ∧
        (∀ (t : Fin AS18_T) (ht : AS18_T - rem < t.val),
          ls' t =
            let prev_old := (ls ⟨t.val - 1, by omega⟩).avgs
            let prev_new := (ls' ⟨t.val - 1, by omega⟩).avgs
            (prev_new.drop prev_old.length).foldl levelStep (ls t)) ∧
        (∀ (t : Fin AS18_T) (c : Fin m → Bool),
          let idx : Fin (2 ^ AS18_BETA) := ⟨∑ u : Fin m, if c u then 2 ^ u.val else 0, by
            exact lt_of_lt_of_le (cosetBits_lt c) (Nat.pow_le_pow_right (by decide) hm)⟩
          (oraclePush D MU pos m hm rem st cur).table t idx = (ls' t).slot c) ∧
        (∀ (t : Fin AS18_T) (d : Fin m → Int),
          d ∈ (ls' t).diffs → (∃ u : Fin m, d u ≠ 0) →
          (oraclePush D MU pos m hm rem st cur).bestNorm ≤ as18ProjNorm MU D pos m d) := by
    intro rem
    induction rem with
    | zero =>
      intro st cur ls htab hbest _
      refine ⟨ls, fun _ _ => rfl, fun t ht => by omega, fun t ht => by omega, htab, hbest⟩
    | succ rem ih =>
      intro st cur ls htab hbest hrem
      have hlvl : AS18_T - (rem + 1) < AS18_T := by omega
      let t0 : Fin AS18_T := ⟨AS18_T - (rem + 1), hlvl⟩
      let c0 := parityCoset cur
      let idx0 : Fin (2 ^ AS18_BETA) := ⟨cosetIdx m cur,
        lt_of_lt_of_le (cosetIdx_lt cur) (Nat.pow_le_pow_right (by decide) hm)⟩
      have hidx0 : idx0 = ⟨∑ u : Fin m, if c0 u then 2 ^ u.val else 0,
          lt_of_lt_of_le (cosetBits_lt c0) (Nat.pow_le_pow_right (by decide) hm)⟩ :=
        Fin.ext (hcoset_eq cur)
      have hslot_eq : st.table t0 idx0 = (ls t0).slot c0 := by rw [hidx0]; exact htab t0 c0
      unfold oraclePush; dsimp only; rw [dif_pos hlvl]
      cases hs : (ls t0).slot c0 with
      | none =>
        have hst_none : st.table t0 idx0 = none := hslot_eq.trans hs
        -- Construct ls' updating only t0
        let ls' : Fin AS18_T → LevelState m := fun t => if t = t0 then levelStep (ls t0) cur else ls t
        refine ⟨ls', fun t ht => if_neg (fun h => by subst h; simp [t0] at ht),
          fun t ht => by have : t = t0 := Fin.ext ht; dsimp only [ls']; rw [this, if_pos rfl],
          fun t ht => by
            dsimp only [ls']
            rw [if_neg (fun h => by subst h; simp [t0] at ht)]
            by_cases hprev : t.val - 1 = t0.val
            · have hp : (⟨t.val - 1, by omega⟩ : Fin AS18_T) = t0 := Fin.ext hprev
              rw [hp, if_pos rfl]
              have havgs : (levelStep (ls t0) cur).avgs = (ls t0).avgs := by
                unfold levelStep; dsimp only; rw [hs]
              rw [havgs, List.drop_length]; rfl
            · have hp : (⟨t.val - 1, by omega⟩ : Fin AS18_T) ≠ t0 := fun h => hprev (congrArg Fin.val h)
              rw [if_neg hp, List.drop_length]; rfl,
          fun t c => ?_, fun t d hd hne => ?_⟩
        · rw [hst_none]
          dsimp only [OracleState.setSlot, ls']
          by_cases ht : t = t0
          · subst ht; rw [if_pos rfl]
            unfold levelStep; dsimp only; rw [hs]; dsimp only
            by_cases hc : c = c0
            · subst hc; rw [if_pos ⟨rfl, hidx0.symm⟩, if_pos rfl]
            · rw [if_neg (fun h => hc (hcoset_inj c c0 (by
                have := congrArg Fin.val h.2; dsimp only at this; rw [hcoset_eq cur] at this; exact this))), if_neg hc]
              exact htab t0 c
          · rw [if_neg ht, if_neg (fun h => ht h.1)]
            exact htab t c
        · rw [hst_none]
          dsimp only [OracleState.setSlot, ls'] at hd ⊢
          by_cases ht : t = t0
          · subst ht; rw [if_pos rfl] at hd
            have hdeq : (levelStep (ls t0) cur).diffs = (ls t0).diffs := by
              unfold levelStep; dsimp only; rw [hs]
            rw [hdeq] at hd; exact hbest t0 d hd hne
          · rw [if_neg ht] at hd; exact hbest t d hd hne
      | some slot =>
        have hst_some : st.table t0 idx0 = some slot := hslot_eq.trans hs
        let st1 := st.setSlot t0 idx0 none
        let diff : Fin m → Int := fun u => (slot u - cur u) / 2
        let avg  : Fin m → Int := fun u => (slot u + cur u) / 2
        let st2 := if (∃ u : Fin m, diff u ≠ 0) ∧ as18ProjNorm MU D pos m diff < st1.bestNorm then
            { st1 with found := true, bestNorm := as18ProjNorm MU D pos m diff, bestC := diff }
          else st1
        let ls1 : Fin AS18_T → LevelState m := fun t => if t = t0 then levelStep (ls t0) cur else ls t
        have hst2_le : st2.bestNorm ≤ st.bestNorm := by
          dsimp only [st2]; split_ifs with h
          · exact le_of_lt h.2
          · exact le_rfl
        have htab1 : ∀ (t : Fin AS18_T) (c : Fin m → Bool),
            let idx : Fin (2 ^ AS18_BETA) := ⟨∑ u : Fin m, if c u then 2 ^ u.val else 0, by
              exact lt_of_lt_of_le (cosetBits_lt c) (Nat.pow_le_pow_right (by decide) hm)⟩
            st2.table t idx = (ls1 t).slot c := by
          intro t c
          have htb : st2.table = st1.table := by dsimp only [st2]; split_ifs <;> rfl
          rw [htb]; dsimp only [st1, OracleState.setSlot, ls1]
          by_cases ht : t = t0
          · subst ht; rw [if_pos rfl]
            unfold levelStep; dsimp only; rw [hs]; dsimp only
            by_cases hc : c = c0
            · subst hc; rw [if_pos ⟨rfl, hidx0.symm⟩, if_pos rfl]
            · rw [if_neg (fun h => hc (hcoset_inj c c0 (by
                have := congrArg Fin.val h.2; rw [hidx0] at this; exact this))), if_neg hc]
              exact htab t0 c
          · rw [if_neg ht, if_neg (fun h => ht h.1)]; exact htab t c
        have hbest1 : ∀ (t : Fin AS18_T) (d : Fin m → Int),
            d ∈ (ls1 t).diffs → (∃ u : Fin m, d u ≠ 0) →
            st2.bestNorm ≤ as18ProjNorm MU D pos m d := by
          intro t d hd hne
          dsimp only [ls1] at hd
          by_cases ht : t = t0
          · subst ht; rw [if_pos rfl] at hd
            unfold levelStep at hd; dsimp only at hd; rw [hs] at hd; dsimp only at hd
            rw [List.mem_append, List.mem_singleton] at hd
            rcases hd with hd | rfl
            · exact le_trans hst2_le (hbest t0 d hd hne)
            · dsimp only [st2]
              split_ifs with hcond
              · exact le_rfl
              · push Not at hcond; exact hcond hne
          · rw [if_neg ht] at hd; exact le_trans hst2_le (hbest t d hd hne)
        obtain ⟨ls', hlt, heq, hgt, htab', hbest'⟩ := ih st2 avg ls1 htab1 hbest1 (by omega)
        have hsub : AS18_T - rem = AS18_T - (rem + 1) + 1 := by omega
        refine ⟨ls', ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht; rw [hlt t (by omega)]; exact if_neg (fun h => by subst h; simp [t0] at ht)
        · intro t ht; rw [hlt t (by omega)]; have : t = t0 := Fin.ext ht; subst this; exact if_pos rfl
        · intro t ht
          by_cases ht1 : t.val = AS18_T - rem
          · rw [heq t ht1]
            have ht_lt : t.val < AS18_T := t.isLt
            have hp : (⟨t.val - 1, by omega⟩ : Fin AS18_T) = t0 := Fin.ext (by simp [t0]; omega)
            rw [hp, hlt t0 (by simp [t0]; omega)]
            dsimp only [ls1]; rw [if_pos rfl]
            have havgs : (levelStep (ls t0) cur).avgs = (ls t0).avgs ++ [avg] := by
              unfold levelStep; dsimp only; rw [hs]
            rw [havgs, List.drop_left]
            rw [if_neg (fun h => by subst h; simp [t0] at ht1; omega)]; rfl
          · have hgt' : AS18_T - rem < t.val := by omega
            have hrec := hgt t hgt'
            dsimp only at hrec
            have hls_t : ls1 t = ls t := if_neg (fun h => by subst h; simp [t0] at ht)
            have hls_p : ls1 ⟨t.val - 1, by omega⟩ = ls ⟨t.val - 1, by omega⟩ :=
              if_neg (fun h => by have := congrArg Fin.val h; simp [t0] at this; omega)
            rw [hls_t, hls_p] at hrec; exact hrec
        · intro t c; rw [hst_some]; exact htab' t c
        · intro t d hd hne; rw [hst_some]; exact hbest' t d hd hne
  -- Now induct on `xs` via `List.reverseRecOn`!
  intro xs
  refine List.reverseRecOn xs ?_ ?_
  · refine ⟨fun t c => ?_, fun t d hd _ => ?_⟩
    · have hem : (iterLevelStream t.val ([] : List (Fin m → Int))) = LevelState.empty m := by
        induction t.val with
        | zero => rfl
        | succ k ihk => unfold iterLevelStream; rw [ihk]; rfl
      rw [hem]; exact hempty t _
    · have hem : (iterLevelStream t.val ([] : List (Fin m → Int))) = LevelState.empty m := by
        induction t.val with
        | zero => rfl
        | succ k ihk => unfold iterLevelStream; rw [ihk]; rfl
      rw [hem] at hd; simp [LevelState.empty] at hd
  · intro xs x ⟨htab, hbest⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    let st := xs.foldl (oraclePush D MU pos m hm AS18_T) st0
    let ls : Fin AS18_T → LevelState m := fun t => iterLevelStream t.val xs
    obtain ⟨ls', _, heq, hgt, htab', hbest'⟩ := hpush AS18_T st x ls htab hbest le_rfl
    have hls'_eq : ∀ t : Fin AS18_T, ls' t = iterLevelStream t.val (xs ++ [x]) := by
      intro t
      induction ht : t.val generalizing t with
      | zero =>
        rw [heq t (by omega)]
        dsimp only [ls]; rw [ht]; unfold iterLevelStream levelStream
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      | succ k ihk =>
        have hgt_t : AS18_T - AS18_T < t.val := by rw [Nat.sub_self, ht]; exact Nat.succ_pos k
        have hrec := hgt t hgt_t
        dsimp only at hrec
        have ht1_lt : t.val - 1 < AS18_T := Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
        have hp_eq : ls' ⟨t.val - 1, ht1_lt⟩ = iterLevelStream k (xs ++ [x]) :=
          ihk ⟨t.val - 1, ht1_lt⟩ (by dsimp; omega)
        have hls_p : (ls ⟨t.val - 1, ht1_lt⟩).avgs = (iterLevelStream k xs).avgs := by
          dsimp only [ls]; rw [show t.val - 1 = k by omega]
        -- Note `(iterLevelStream k xs).avgs` is a prefix of `(iterLevelStream k (xs ++ [x])).avgs`!
        have hpref : ∀ (r : Nat),
            (iterLevelStream r xs).avgs <+: (iterLevelStream r (xs ++ [x])).avgs := by
          intro r
          induction r with
          | zero =>
            unfold iterLevelStream levelStream
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            unfold levelStep; dsimp only; split <;> simp
          | succ r ihr =>
            obtain ⟨suf, hsuf⟩ := ihr
            unfold iterLevelStream levelStream
            rw [← hsuf, List.foldl_append]
            have hmono : ∀ (l : List (Fin m → Int)) (s : LevelState m),
                s.avgs <+: (l.foldl levelStep s).avgs := by
              intro l
              induction l with
              | nil => intro s; exact List.prefix_rfl
              | cons y l ihl =>
                intro s; rw [List.foldl_cons]
                have h1 : s.avgs <+: (levelStep s y).avgs := by
                  unfold levelStep; dsimp only; split <;> simp
                exact h1.trans (ihl _)
            exact hmono suf _
        obtain ⟨suf, hsuf⟩ := hpref k
        rw [hp_eq, hls_p, ← hsuf, List.drop_left] at hrec
        rw [hrec]
        dsimp only [ls]; rw [ht]; unfold iterLevelStream levelStream
        rw [← hsuf, List.foldl_append]
    exact ⟨fun t c => by rw [← hls'_eq t]; exact htab' t c,
      fun t d hd hne => by rw [← hls'_eq t] at hd; exact hbest' t d hd hne⟩

-- =====================================================================
-- 3. Multi-Level Exact AS18 Hit Probability (Breadth-First Coset Induction)
-- =====================================================================

/-- Product PMF on `∏ i : Fin N, { x // inCoset (cs i) x }` under real matrix `R` and scale `s`. -/
noncomputable def cosetProdPmf {m N : Nat} (R : Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (cs : Fin N → (Fin m → Bool)) (xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x }) : ℝ :=
  ∏ i : Fin N, gaussRhoR R s (xs i).1 / cosetMassR R s (cs i)

theorem cosetProdPmf_nonneg {m N : Nat} {R : Matrix (Fin m) (Fin m) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (cs : Fin N → (Fin m → Bool))
    (xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x }) :
    0 ≤ cosetProdPmf R s cs xs :=
  Finset.prod_nonneg fun i _ => div_nonneg (gaussRhoR_pos R s _).le (cosetMassR_pos hdet hs _).le

theorem summable_cosetProdPmf {m N : Nat} {R : Matrix (Fin m) (Fin m) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (cs : Fin N → (Fin m → Bool)) :
    Summable (cosetProdPmf R s cs) ∧ ∑' xs, cosetProdPmf R s cs xs = 1 := by
  induction N with
  | zero =>
    have h1 : ∀ xs : (i : Fin 0) → { x : Fin m → Int // inCoset (cs i) x }, cosetProdPmf R s cs xs = 1 := by
      intro xs; unfold cosetProdPmf; simp
    simp_rw [h1]
    exact ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩
  | succ N ih =>
    let cs' : Fin N → (Fin m → Bool) := fun i => cs i.succ
    obtain ⟨hsum', hone'⟩ := ih cs'
    have hsum0 : Summable (fun x : { x : Fin m → Int // inCoset (cs 0) x } =>
        gaussRhoR R s x.1 / cosetMassR R s (cs 0)) :=
      ((summable_gaussRhoR hdet hs).subtype _).div_const _
    have hone0 : ∑' x : { x : Fin m → Int // inCoset (cs 0) x },
        gaussRhoR R s x.1 / cosetMassR R s (cs 0) = 1 := by
      rw [tsum_div_const]; exact div_self (cosetMassR_pos hdet hs (cs 0)).ne'
    let e : ((i : Fin (N + 1)) → { x : Fin m → Int // inCoset (cs i) x }) ≃
        { x : Fin m → Int // inCoset (cs 0) x } × ((i : Fin N) → { x : Fin m → Int // inCoset (cs' i) x }) :=
      { toFun := fun xs => (xs 0, fun i => xs i.succ)
        invFun := fun p i => Fin.cases p.1 p.2 i
        left_inv := fun xs => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    have hprod_eq : ∀ xs, cosetProdPmf R s cs xs =
        (gaussRhoR R s (e xs).1.1 / cosetMassR R s (cs 0)) * cosetProdPmf R s cs' (e xs).2 := fun xs => by
      unfold cosetProdPmf; rw [Fin.prod_univ_succ]; rfl
    have hsum_p : Summable (fun p : { x : Fin m → Int // inCoset (cs 0) x } ×
          ((i : Fin N) → { x : Fin m → Int // inCoset (cs' i) x }) =>
        (gaussRhoR R s p.1.1 / cosetMassR R s (cs 0)) * cosetProdPmf R s cs' p.2) :=
      hsum0.mul_of_nonneg hsum' (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
        (fun _ => cosetProdPmf_nonneg hdet hs cs' _)
    have hsum_all : Summable (cosetProdPmf R s cs) := by
      rw [show cosetProdPmf R s cs = (fun p => (gaussRhoR R s p.1.1 / cosetMassR R s (cs 0)) * cosetProdPmf R s cs' p.2) ∘ e from
        funext hprod_eq]
      exact (e.summable_iff).mpr hsum_p
    refine ⟨hsum_all, ?_⟩
    have hts : (∑' xs, cosetProdPmf R s cs xs) = ∑' p : { x : Fin m → Int // inCoset (cs 0) x } × ((i : Fin N) → { x : Fin m → Int // inCoset (cs' i) x }), (gaussRhoR R s p.1.1 / cosetMassR R s (cs 0)) * cosetProdPmf R s cs' p.2 := by
      rw [← e.tsum_eq]; exact tsum_congr hprod_eq
    rw [hts, ← hsum0.tsum_mul_tsum hsum' hsum_p, hone0, hone', mul_one]

/-- Purely combinatorial pairing of indices `Fin N` determined solely by a coset sequence
`cs : Fin N → (Fin m → Bool)`. -/
structure PairingState (m N : Nat) where
  slot : (Fin m → Bool) → Option (Fin N)
  pairs : List (Fin N × Fin N)

def pairingStep {m N : Nat} (cs : Fin N → (Fin m → Bool)) (ps : PairingState m N) (i : Fin N) :
    PairingState m N :=
  let c := cs i
  match ps.slot c with
  | none => { ps with slot := fun c' => if c' = c then some i else ps.slot c' }
  | some j =>
      { slot := fun c' => if c' = c then none else ps.slot c'
        pairs := ps.pairs ++ [(j, i)] }

def cosetPairing {m N : Nat} (cs : Fin N → (Fin m → Bool)) : List (Fin N × Fin N) :=
  ((List.finRange N).foldl (pairingStep cs) { slot := fun _ => none, pairs := [] }).pairs

/-- Key combinatorial properties of `cosetPairing cs`:
1. Every pair `(j, i)` has matching coset `cs j = cs i`,
2. All `2 * P` paired indices are pairwise distinct (`Nodup`),
3. Applying `levelStream` to `List.ofFn (fun i => (xs i).1)` produces EXACTLY
   `diffs = pairs.map (fun (j, i) => halfDiffVec (xs j) (xs i))` and
   `avgs  = pairs.map (fun (j, i) => avgVec (xs j) (xs i))`! -/
theorem cosetPairing_spec {m N : Nat} (cs : Fin N → (Fin m → Bool))
    (xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x }) :
    (∀ p ∈ cosetPairing cs, cs p.1 = cs p.2) ∧
    ((cosetPairing cs).flatMap fun p => [p.1, p.2]).Nodup ∧
    (levelStream (List.ofFn fun i => (xs i).1)).diffs =
      (cosetPairing cs).map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1) ∧
    (levelStream (List.ofFn fun i => (xs i).1)).avgs =
      (cosetPairing cs).map (fun p => avgVec (xs p.1).1 (xs p.2).1) := by
  have hfold : ∀ (l : List (Fin N)) (ps : PairingState m N),
      l.Nodup →
      (∀ c j, ps.slot c = some j → cs j = c ∧ j ∉ l) →
      (∀ p ∈ ps.pairs, cs p.1 = cs p.2) →
      (∀ p ∈ ps.pairs, p.1 ∉ l ∧ p.2 ∉ l) →
      (∀ c1 c2 j1 j2, ps.slot c1 = some j1 → ps.slot c2 = some j2 → j1 = j2 → c1 = c2) →
      (∀ c j, ps.slot c = some j → j ∉ ps.pairs.flatMap fun p => [p.1, p.2]) →
      (ps.pairs.flatMap fun p => [p.1, p.2]).Nodup →
      let ps' := l.foldl (pairingStep cs) ps
      let ls0 : LevelState m :=
        { slot := fun c => (ps.slot c).map (fun j => (xs j).1)
          diffs := ps.pairs.map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1)
          avgs  := ps.pairs.map (fun p => avgVec (xs p.1).1 (xs p.2).1) }
      let ls' := (l.map fun i => (xs i).1).foldl levelStep ls0
      (∀ p ∈ ps'.pairs, cs p.1 = cs p.2) ∧
      (ps'.pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
      ls'.diffs = ps'.pairs.map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1) ∧
      ls'.avgs  = ps'.pairs.map (fun p => avgVec (xs p.1).1 (xs p.2).1) := by
    intro l
    induction l with
    | nil =>
      intro ps _ _ hcs _ _ _ hnd
      exact ⟨hcs, hnd, rfl, rfl⟩
    | cons i l ih =>
      intro ps hnd_l hslot_l hcs hp_l hinj hdisj hnd_p
      rw [List.nodup_cons] at hnd_l
      simp only [List.foldl_cons, List.map_cons]
      have hpar_i : parityCoset (xs i).1 = cs i := (xs i).2
      have hstep_eq : levelStep
          { slot := fun c => (ps.slot c).map (fun j => (xs j).1)
            diffs := ps.pairs.map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1)
            avgs  := ps.pairs.map (fun p => avgVec (xs p.1).1 (xs p.2).1) } (xs i).1 =
          { slot := fun c => ((pairingStep cs ps i).slot c).map (fun j => (xs j).1)
            diffs := (pairingStep cs ps i).pairs.map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1)
            avgs  := (pairingStep cs ps i).pairs.map (fun p => avgVec (xs p.1).1 (xs p.2).1) } := by
        unfold levelStep pairingStep; dsimp only; rw [hpar_i]
        cases hs : ps.slot (cs i) with
        | none =>
          simp only [Option.map_none]
          congr 1; funext c'; by_cases hc : c' = cs i <;> simp [hc]
        | some j =>
          simp only [Option.map_some, List.map_append, List.map_singleton]
          congr 1; funext c'; by_cases hc : c' = cs i <;> simp [hc]
      rw [hstep_eq]
      apply ih (pairingStep cs ps i) hnd_l.2
      · intro c j hj
        unfold pairingStep at hj; dsimp only at hj
        cases hs : ps.slot (cs i) with
        | none =>
          rw [hs] at hj; dsimp only at hj
          split_ifs at hj with hc
          · injection hj with hj; subst hj; exact ⟨hc.symm, hnd_l.1⟩
          · obtain ⟨h1, h2⟩ := hslot_l c j hj; exact ⟨h1, fun h => h2 (List.mem_cons_of_mem i h)⟩
        | some j0 =>
          rw [hs] at hj; dsimp only at hj
          by_cases hc : c = cs i
          · rw [if_pos hc] at hj; cases hj
          · rw [if_neg hc] at hj; obtain ⟨h1, h2⟩ := hslot_l c j hj; exact ⟨h1, fun h => h2 (List.mem_cons_of_mem i h)⟩
      · intro p hp
        unfold pairingStep at hp; dsimp only at hp
        cases hs : ps.slot (cs i) with
        | none => rw [hs] at hp; exact hcs p hp
        | some j0 =>
          rw [hs] at hp; dsimp only at hp; rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hcs p hp
          · exact (hslot_l (cs i) j0 hs).1
      · intro p hp
        unfold pairingStep at hp; dsimp only at hp
        cases hs : ps.slot (cs i) with
        | none =>
          rw [hs] at hp; obtain ⟨h1, h2⟩ := hp_l p hp
          exact ⟨fun h => h1 (List.mem_cons_of_mem i h), fun h => h2 (List.mem_cons_of_mem i h)⟩
        | some j0 =>
          rw [hs] at hp; dsimp only at hp; rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · obtain ⟨h1, h2⟩ := hp_l p hp
            exact ⟨fun h => h1 (List.mem_cons_of_mem i h), fun h => h2 (List.mem_cons_of_mem i h)⟩
          · exact ⟨fun h => (hslot_l (cs i) j0 hs).2 (List.mem_cons_of_mem i h), hnd_l.1⟩
      · intro c1 c2 j1 j2 h1 h2 heq
        subst heq; unfold pairingStep at h1 h2; dsimp only at h1 h2
        cases hs : ps.slot (cs i) with
        | none =>
          rw [hs] at h1 h2; dsimp only at h1 h2
          split_ifs at h1 h2 with hc1 hc2 hc2
          · rw [hc1, hc2]
          · injection h1 with h1; subst h1; exact absurd List.mem_cons_self (hslot_l c2 _ h2).2
          · injection h2 with h2; subst h2; exact absurd List.mem_cons_self (hslot_l c1 _ h1).2
          · exact hinj c1 c2 j1 j1 h1 h2 rfl
        | some j0 =>
          rw [hs] at h1 h2; dsimp only at h1 h2
          split_ifs at h1 h2 with hc1 hc2 hc2 <;> try cases h1 <;> try cases h2
          exact hinj c1 c2 j1 j1 h1 h2 rfl
      · intro c j hj hmem
        unfold pairingStep at hj hmem; dsimp only at hj hmem
        cases hs : ps.slot (cs i) with
        | none =>
          rw [hs] at hj hmem; dsimp only at hj hmem
          split_ifs at hj with hc
          · injection hj with hj; subst hj
            rw [List.mem_flatMap] at hmem
            obtain ⟨p, hp, hpi⟩ := hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
            rcases hpi with rfl | rfl
            · exact (hp_l p hp).1 List.mem_cons_self
            · exact (hp_l p hp).2 List.mem_cons_self
          · exact hdisj c j hj hmem
        | some j0 =>
          rw [hs] at hj hmem; dsimp only at hj hmem
          by_cases hc : c = cs i
          · rw [if_pos hc] at hj; cases hj
          · rw [if_neg hc] at hj; rw [List.flatMap_append, List.mem_append] at hmem
            rcases hmem with hmem | hmem
            · exact hdisj c j hj hmem
            · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · exact hc (hinj c (cs i) j j hj hs rfl)
              · exact (hslot_l c j hj).2 List.mem_cons_self
      · unfold pairingStep; dsimp only
        cases hs : ps.slot (cs i) with
        | none => exact hnd_p
        | some j0 =>
          dsimp only; rw [List.flatMap_append, List.nodup_append]
          refine ⟨hnd_p, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
            intro heq; subst heq; exact (hslot_l (cs j0) j0 hs).2 List.mem_cons_self
          · intro x hx y hy heq; subst heq
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hdisj (cs i) x hs hx
            · rw [List.mem_flatMap] at hx
              obtain ⟨p, hp, hpi⟩ := hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
              rcases hpi with rfl | rfl
              · exact (hp_l p hp).1 List.mem_cons_self
              · exact (hp_l p hp).2 List.mem_cons_self
  have hof : (List.finRange N).map (fun i => (xs i).1) = List.ofFn (fun i => (xs i).1) :=
    (List.ofFn_eq_map (f := fun i => (xs i).1)).symm
  have h := hfold (List.finRange N) { slot := fun _ => none, pairs := [] }
    (List.nodup_finRange N) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) List.nodup_nil
  rw [hof] at h
  exact h

/-- Marginalization over unpaired indices: for any list of pairwise-distinct pairs
`pairs : List (Fin N × Fin N)` with `cs p.1 = cs p.2`, the pushforward of `cosetProdPmf R s cs`
onto the paired coordinates `r ↦ (xs (pairs[r].1), xs (pairs[r].2))` is the exact product PMF
over `r : Fin pairs.length`! -/
theorem tsum_cosetProdPmf_pairs {m N : Nat} {R : Matrix (Fin m) (Fin m) ℝ} (hdet : R.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (cs : Fin N → (Fin m → Bool))
    (pairs : List (Fin N × Fin N))
    (hnd : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (F : ((r : Fin pairs.length) →
        { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
        { y : Fin m → Int // inCoset (cs (pairs[r].2)) y }) → ℝ)
    (hF_nn : ∀ yp, 0 ≤ F yp) (hF_le : ∀ yp, F yp ≤ 1) :
    (∑' xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x },
      F (fun r => (xs (pairs[r].1), xs (pairs[r].2))) * cosetProdPmf R s cs xs) =
    ∑' yp : (r : Fin pairs.length) →
        { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
        { y : Fin m → Int // inCoset (cs (pairs[r].2)) y },
      F yp * ∏ r : Fin pairs.length,
        (gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
        (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2))) := by
  -- Partition `Fin N` into `S = { i | i ∈ pairs.flatMap [p.1, p.2] }` and its complement `Sᶜ`
  let L := pairs.flatMap fun p => [p.1, p.2]
  let idxSet : Finset (Fin N) := L.toFinset
  -- Build equivalence `Fin pairs.length × Bool ≃ { i : Fin N // i ∈ idxSet }`
  let toPairIdx : Fin pairs.length × Bool → Fin N := fun q => if q.2 then pairs[q.1].2 else pairs[q.1].1
  have hmem_idx : ∀ q : Fin pairs.length × Bool, toPairIdx q ∈ idxSet := fun ⟨r, b⟩ => by
    simp only [idxSet, List.mem_toFinset, L, List.mem_flatMap, toPairIdx]
    refine ⟨pairs[r], List.getElem_mem r.isLt, ?_⟩
    cases b <;> simp
  have hget_gen : ∀ (ps : List (Fin N × Fin N)) (r : Fin ps.length) (b : Bool),
      ∃ hlt : 2 * r.val + (if b then 1 else 0) < (ps.flatMap fun p => [p.1, p.2]).length,
        (ps.flatMap fun p => [p.1, p.2])[2 * r.val + if b then 1 else 0]'hlt =
          if b then ps[r].2 else ps[r].1 := by
    intro ps
    induction ps with
    | nil => intro r; exact Fin.elim0 r
    | cons p ps ih =>
      intro r b
      cases r using Fin.cases with
      | zero => cases b <;> exact ⟨by simp, by simp⟩
      | succ r' =>
        obtain ⟨hlt, heq⟩ := ih r' b
        refine ⟨by simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, Fin.val_succ]; omega, ?_⟩
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, Fin.val_succ, List.getElem_cons_succ]
        have hidx : 2 * (r'.val + 1) + (if b = true then 1 else 0) =
            (2 * r'.val + (if b = true then 1 else 0)) + 2 := by omega
        simp only [hidx, List.getElem_cons_succ]
        exact heq
  have hget : ∀ (r : Fin pairs.length) (b : Bool),
      ∃ hlt : 2 * r.val + (if b then 1 else 0) < L.length,
        L[2 * r.val + if b then 1 else 0]'hlt = toPairIdx (r, b) := hget_gen pairs
  have hinj_idx : Function.Injective toPairIdx := by
    intro ⟨r1, b1⟩ ⟨r2, b2⟩ heq
    obtain ⟨hlt1, h1⟩ := hget r1 b1
    obtain ⟨hlt2, h2⟩ := hget r2 b2
    have hinjL := List.nodup_iff_injective_getElem.mp hnd
    have heqL : (⟨2 * r1.val + if b1 then 1 else 0, hlt1⟩ : Fin L.length) = ⟨2 * r2.val + if b2 then 1 else 0, hlt2⟩ :=
      hinjL (h1.trans (heq.trans h2.symm))
    have heqL := congrArg Fin.val heqL
    cases b1 <;> cases b2 <;> simp at heqL ⊢
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)
  have hsurj_idx : ∀ i : { i : Fin N // i ∈ idxSet }, ∃ q : Fin pairs.length × Bool, toPairIdx q = i.1 := by
    intro ⟨i, hi⟩
    simp only [idxSet, List.mem_toFinset, L, List.mem_flatMap] at hi
    obtain ⟨p, hp, hpi⟩ := hi
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi
    rcases hpi with rfl | rfl
    · exact ⟨(⟨r, hr⟩, false), rfl⟩
    · exact ⟨(⟨r, hr⟩, true), rfl⟩
  let eIdx : (Fin pairs.length × Bool) ≃ { i : Fin N // i ∈ idxSet } :=
    Equiv.ofBijective (fun q => ⟨toPairIdx q, hmem_idx q⟩)
      ⟨fun _ _ h => hinj_idx (congrArg Subtype.val h), fun i =>
        let ⟨q, hq⟩ := hsurj_idx i; ⟨q, Subtype.ext hq⟩⟩
  -- Split `xs : (i : Fin N) → _` into `(yp, rest)`
  let eSplit : ((i : Fin N) → { x : Fin m → Int // inCoset (cs i) x }) ≃
      ((r : Fin pairs.length) →
        { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
        { y : Fin m → Int // inCoset (cs (pairs[r].2)) y }) ×
      ((j : { j : Fin N // j ∉ idxSet }) → { x : Fin m → Int // inCoset (cs j.1) x }) :=
    { toFun := fun xs => (fun r => (xs (pairs[r].1), xs (pairs[r].2)), fun j => xs j.1)
      invFun := fun p i =>
        if hi : i ∈ idxSet then
          let q := eIdx.symm ⟨i, hi⟩
          have hq : toPairIdx q = i := congrArg Subtype.val (eIdx.apply_symm_apply ⟨i, hi⟩)
          ⟨if q.2 then (p.1 q.1).2.1 else (p.1 q.1).1.1, by
            cases hb : q.2
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hi' : pairs[q.1].1 = i := by simpa [toPairIdx, hb] using hq
              rw [← hi']; exact (p.1 q.1).1.2
            · simp only [↓reduceIte]
              have hi' : pairs[q.1].2 = i := by simpa [toPairIdx, hb] using hq
              rw [← hi']; exact (p.1 q.1).2.2⟩
        else p.2 ⟨i, hi⟩
      left_inv := fun xs => by
        funext i; apply Subtype.ext; dsimp only
        by_cases hi : i ∈ idxSet
        · rw [dif_pos hi]
          have hq : toPairIdx (eIdx.symm ⟨i, hi⟩) = i := congrArg Subtype.val (eIdx.apply_symm_apply ⟨i, hi⟩)
          by_cases hb : (eIdx.symm ⟨i, hi⟩).2 = true
          · simp only [hb, ↓reduceIte]
            have hi' : pairs[(eIdx.symm ⟨i, hi⟩).1].2 = i := by simpa [toPairIdx, hb] using hq
            exact congrArg (fun k => (xs k).1) hi'
          · simp only [hb, ↓reduceIte]
            have hi' : pairs[(eIdx.symm ⟨i, hi⟩).1].1 = i := by simpa [toPairIdx, hb] using hq
            exact congrArg (fun k => (xs k).1) hi'
        · rw [dif_neg hi]
      right_inv := fun ⟨yp, rest⟩ => by
        apply Prod.ext
        · funext r; apply Prod.ext <;> apply Subtype.ext
          · dsimp only
            have h1 : pairs[r].1 ∈ idxSet := hmem_idx (r, false)
            rw [dif_pos h1]
            have hq : eIdx.symm ⟨pairs[r].1, h1⟩ = (r, false) := eIdx.symm_apply_apply (r, false)
            simp only [hq, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (fun k => (yp k).1.1) (congrArg Prod.fst hq)
          · dsimp only
            have h2 : pairs[r].2 ∈ idxSet := hmem_idx (r, true)
            rw [dif_pos h2]
            have hq : eIdx.symm ⟨pairs[r].2, h2⟩ = (r, true) := eIdx.symm_apply_apply (r, true)
            simp only [hq, ↓reduceIte]
            exact congrArg (fun k => (yp k).2.1) (congrArg Prod.fst hq)
        · funext ⟨j, hj⟩; dsimp only; rw [dif_neg hj] }
  -- Factor `cosetProdPmf` along `eSplit`
  have hfac : ∀ xs, cosetProdPmf R s cs xs =
      (∏ r : Fin pairs.length,
        (gaussRhoR R s ((eSplit xs).1 r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
        (gaussRhoR R s ((eSplit xs).1 r).2.1 / cosetMassR R s (cs (pairs[r].2)))) *
      (∏ j : { j : Fin N // j ∉ idxSet },
        gaussRhoR R s ((eSplit xs).2 j).1 / cosetMassR R s (cs j.1)) := by
    intro xs
    unfold cosetProdPmf
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ idxSet)]
    congr 1
    · have hsub : (∏ i ∈ Finset.univ.filter (fun i : Fin N => i ∈ idxSet),
            gaussRhoR R s (xs i).1 / cosetMassR R s (cs i)) =
          ∏ i : { i : Fin N // i ∈ idxSet }, gaussRhoR R s (xs i.1).1 / cosetMassR R s (cs i.1) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact (Finset.prod_coe_sort idxSet (fun i => gaussRhoR R s (xs i).1 / cosetMassR R s (cs i))).symm
      rw [hsub, ← Fintype.prod_equiv eIdx _ _ (fun _ => rfl), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Fintype.prod_bool, mul_comm]; rfl
    · have hfc : Finset.univ.filter (fun i : Fin N => i ∉ idxSet) = idxSetᶜ := by ext i; simp
      rw [hfc]
      have heq : (∏ i ∈ idxSetᶜ, gaussRhoR R s (xs i).1 / cosetMassR R s (cs i)) =
          ∏ j : { j : Fin N // j ∈ idxSetᶜ }, gaussRhoR R s (xs j.1).1 / cosetMassR R s (cs j.1) :=
        (Finset.prod_coe_sort idxSetᶜ (fun i => gaussRhoR R s (xs i).1 / cosetMassR R s (cs i))).symm
      rw [heq]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_compl) _ _ fun _ => rfl
  -- Sum of `rest` factor equals 1!
  have hrest_sum : Summable (fun rest : (j : { j : Fin N // j ∉ idxSet }) →
        { x : Fin m → Int // inCoset (cs j.1) x } =>
        ∏ j, gaussRhoR R s (rest j).1 / cosetMassR R s (cs j.1)) ∧
      (∑' rest : (j : { j : Fin N // j ∉ idxSet }) → { x : Fin m → Int // inCoset (cs j.1) x },
        ∏ j, gaussRhoR R s (rest j).1 / cosetMassR R s (cs j.1)) = 1 := by
    let eC := Fintype.equivFin { j : Fin N // j ∉ idxSet }
    let csC : Fin (Fintype.card { j : Fin N // j ∉ idxSet }) → (Fin m → Bool) := fun k => cs (eC.symm k).1
    obtain ⟨hsC, hoC⟩ := summable_cosetProdPmf hdet hs csC
    let eR : ((j : { j : Fin N // j ∉ idxSet }) → { x : Fin m → Int // inCoset (cs j.1) x }) ≃
        ((k : Fin (Fintype.card { j : Fin N // j ∉ idxSet })) → { x : Fin m → Int // inCoset (csC k) x }) :=
      { toFun := fun rest k => rest (eC.symm k)
        invFun := fun f j => ⟨(f (eC j)).1, by
          have h := (f (eC j)).2; simp only [csC, eC.symm_apply_apply] at h; exact h⟩
        left_inv := fun rest => by
          funext j; apply Subtype.ext; dsimp only
          have hval : ∀ a b : { j : Fin N // j ∉ idxSet }, a = b → (rest a).1 = (rest b).1 := by rintro a _ rfl; rfl
          exact hval _ _ (eC.symm_apply_apply j)
        right_inv := fun f => by
          funext k; apply Subtype.ext; dsimp only
          have hval : ∀ a b : Fin (Fintype.card { j : Fin N // j ∉ idxSet }), a = b → (f a).1 = (f b).1 := by rintro a _ rfl; rfl
          exact hval _ _ (eC.apply_symm_apply k) }
    have hpeq : ∀ rest, (∏ j : { j : Fin N // j ∉ idxSet },
          gaussRhoR R s (rest j).1 / cosetMassR R s (cs j.1)) = cosetProdPmf R s csC (eR rest) := fun rest => by
      unfold cosetProdPmf
      exact (Fintype.prod_equiv eC.symm _ _ fun _ => rfl).symm
    simp_rw [hpeq]
    exact ⟨(eR.summable_iff).mpr hsC, by rw [eR.tsum_eq, hoC]⟩
  -- Conclude via `eSplit.tsum_eq` and `tsum_mul_tsum`!
  have hsum_xs : Summable (fun xs => F (fun r => (xs (pairs[r].1), xs (pairs[r].2))) * cosetProdPmf R s cs xs) :=
    (summable_cosetProdPmf hdet hs cs).1.of_nonneg_of_le
      (fun xs => mul_nonneg (hF_nn _) (cosetProdPmf_nonneg hdet hs cs xs))
      (fun xs => by have := mul_le_mul_of_nonneg_right (hF_le (fun r => (xs (pairs[r].1), xs (pairs[r].2)))) (cosetProdPmf_nonneg hdet hs cs xs); linarith)
  have hsum_split : Summable (fun p : ((r : Fin pairs.length) →
          { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
          { y : Fin m → Int // inCoset (cs (pairs[r].2)) y }) ×
        ((j : { j : Fin N // j ∉ idxSet }) → { x : Fin m → Int // inCoset (cs j.1) x }) =>
      (F p.1 * ∏ r : Fin pairs.length,
        (gaussRhoR R s (p.1 r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
        (gaussRhoR R s (p.1 r).2.1 / cosetMassR R s (cs (pairs[r].2)))) *
      (∏ j : { j : Fin N // j ∉ idxSet },
        gaussRhoR R s (p.2 j).1 / cosetMassR R s (cs j.1))) := by
    have hrew : (fun xs => F (fun r => (xs (pairs[r].1), xs (pairs[r].2))) * cosetProdPmf R s cs xs) =
        (fun p => (F p.1 * ∏ r : Fin pairs.length,
          (gaussRhoR R s (p.1 r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
          (gaussRhoR R s (p.1 r).2.1 / cosetMassR R s (cs (pairs[r].2)))) *
        (∏ j : { j : Fin N // j ∉ idxSet },
          gaussRhoR R s (p.2 j).1 / cosetMassR R s (cs j.1))) ∘ eSplit := by
      funext xs; simp only [Function.comp_apply, hfac xs, mul_assoc]; rfl
    rw [hrew] at hsum_xs
    exact (eSplit.summable_iff).mp hsum_xs
  have hsum_yp : Summable (fun yp : (r : Fin pairs.length) →
        { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
        { y : Fin m → Int // inCoset (cs (pairs[r].2)) y } =>
      F yp * ∏ r : Fin pairs.length,
        (gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
        (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2)))) := by
    have hrest0 : ∃ rest0 : (j : { j : Fin N // j ∉ idxSet }) → { x : Fin m → Int // inCoset (cs j.1) x },
        0 < ∏ j, gaussRhoR R s (rest0 j).1 / cosetMassR R s (cs j.1) := by
      refine ⟨fun j => ⟨fun u => if cs j.1 u then 1 else 0, by funext u; unfold parityCoset; cases h : cs j.1 u <;> simp [h]⟩, ?_⟩
      exact Finset.prod_pos fun j _ => div_pos (gaussRhoR_pos _ _ _) (cosetMassR_pos hdet hs _)
    obtain ⟨rest0, hpos0⟩ := hrest0
    have h1 : Summable (fun yp => (F yp * ∏ r : Fin pairs.length, (gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) * (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2)))) * (∏ j : { j : Fin N // j ∉ idxSet }, gaussRhoR R s (rest0 j).1 / cosetMassR R s (cs j.1))) :=
      hsum_split.comp_injective (i := fun yp => (yp, rest0)) (fun _ _ h => (Prod.mk.inj h).1)
    exact (h1.div_const (∏ j, gaussRhoR R s (rest0 j).1 / cosetMassR R s (cs j.1))).congr fun yp =>
      mul_div_cancel_right₀ _ hpos0.ne'
  have hrew : (fun xs => F (fun r => (xs (pairs[r].1), xs (pairs[r].2))) * cosetProdPmf R s cs xs) =
      (fun p => (F p.1 * ∏ r : Fin pairs.length,
        (gaussRhoR R s (p.1 r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
        (gaussRhoR R s (p.1 r).2.1 / cosetMassR R s (cs (pairs[r].2)))) *
      (∏ j : { j : Fin N // j ∉ idxSet },
        gaussRhoR R s (p.2 j).1 / cosetMassR R s (cs j.1))) ∘ eSplit := by
    funext xs; simp only [Function.comp_apply, hfac xs, mul_assoc]; rfl
  have hts : (∑' xs, F (fun r => (xs (pairs[r].1), xs (pairs[r].2))) * cosetProdPmf R s cs xs) =
      ∑' p : ((r : Fin pairs.length) → { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } × { y : Fin m → Int // inCoset (cs (pairs[r].2)) y }) × ((j : { j : Fin N // j ∉ idxSet }) → { x : Fin m → Int // inCoset (cs j.1) x }), (F p.1 * ∏ r : Fin pairs.length, (gaussRhoR R s (p.1 r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
        (gaussRhoR R s (p.1 r).2.1 / cosetMassR R s (cs (pairs[r].2)))) *
        (∏ j : { j : Fin N // j ∉ idxSet }, gaussRhoR R s (p.2 j).1 / cosetMassR R s (cs j.1)) := by
    rw [← eSplit.tsum_eq]; exact tsum_congr (congrFun hrew)
  rw [hts, ← hsum_yp.tsum_mul_tsum hrest_sum.1 hsum_split, hrest_sum.2, mul_one]

/-- **Multi-Level Exact AS18 Miss-Probability Bound** (conditioned on any input coset sequence `cs`):
If at scale `s_t = s / (√2)^t`, every coset `c` has pair hit probability `≥ p_hit` for `±v`,
then running `iterLevelStream t` on `N` independent draws from `cosetProdPmf R s cs` misses
`±v` with probability at most `(1 - p_hit) ^ (levelPairsLB m N t)`! -/
private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma summable_prod_fin : ∀ (K : Nat) (α : Fin K → Type) (f : ∀ r : Fin K, α r → ℝ),
    (∀ r x, 0 ≤ f r x) → (∀ r, Summable (f r)) →
    Summable (fun y : (r : Fin K) → α r => ∏ r : Fin K, f r (y r)) := by
  intro K
  induction K with
  | zero => intro _ _ _ _; exact Summable.of_finite
  | succ K ih =>
    intro α f hnn hsum
    let e : ((r : Fin (K + 1)) → α r) ≃ α 0 × ((r : Fin K) → α r.succ) :=
      { toFun := fun y => (y 0, fun r => y r.succ)
        invFun := fun p r => Fin.cases p.1 p.2 r
        left_inv := fun y => by funext r; refine Fin.cases rfl (fun _ => rfl) r
        right_inv := fun ⟨_, _⟩ => rfl }
    have hrew : (fun y : (r : Fin (K + 1)) → α r => ∏ r : Fin (K + 1), f r (y r)) =
        (fun p : α 0 × ((r : Fin K) → α r.succ) => f 0 p.1 * ∏ r : Fin K, f r.succ (p.2 r)) ∘ e := by
      funext y; simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl
    rw [hrew]
    exact (e.summable_iff).mpr ((hsum 0).mul_of_nonneg
      (ih (fun r => α r.succ) (fun r => f r.succ) (fun r => hnn r.succ) (fun r => hsum r.succ))
      (hnn 0) (fun _ => Finset.prod_nonneg fun _ _ => hnn _ _))

private lemma tsum_prod_fin : ∀ (K : Nat) (α : Fin K → Type) (f : ∀ r : Fin K, α r → ℝ),
    (∀ r x, 0 ≤ f r x) → (∀ r, Summable (f r)) →
    (∑' y : (r : Fin K) → α r, ∏ r : Fin K, f r (y r)) = ∏ r : Fin K, ∑' x : α r, f r x := by
  intro K
  induction K with
  | zero =>
    intro α f _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, tsum_fintype]; simp
  | succ K ih =>
    intro α f hnn hsum
    let e : ((r : Fin (K + 1)) → α r) ≃ α 0 × ((r : Fin K) → α r.succ) :=
      { toFun := fun y => (y 0, fun r => y r.succ)
        invFun := fun p r => Fin.cases p.1 p.2 r
        left_inv := fun y => by funext r; refine Fin.cases rfl (fun _ => rfl) r
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsum_tail : Summable (fun y : (r : Fin K) → α r.succ => ∏ r : Fin K, f r.succ (y r)) := by
      clear ih e
      induction K with
      | zero => exact Summable.of_finite
      | succ K' ih' =>
        let e' : ((r : Fin (K' + 1)) → α r.succ) ≃ α (0 : Fin (K' + 1)).succ × ((r : Fin K') → α r.succ.succ) :=
          { toFun := fun y => (y 0, fun r => y r.succ)
            invFun := fun p r => Fin.cases p.1 p.2 r
            left_inv := fun y => by funext r; refine Fin.cases rfl (fun _ => rfl) r
            right_inv := fun ⟨_, _⟩ => rfl }
        have hrew' : (fun y : (r : Fin (K' + 1)) → α r.succ => ∏ r : Fin (K' + 1), f r.succ (y r)) =
            (fun p => f (0 : Fin (K' + 1)).succ p.1 * ∏ r : Fin K', f r.succ.succ (p.2 r)) ∘ e' := by
          funext y; simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl
        rw [hrew']
        exact (e'.summable_iff).mpr ((hsum (0 : Fin (K' + 1)).succ).mul_of_nonneg
          (ih' (fun r => α r.succ) (fun r => f r.succ) (fun r => hnn r.succ) (fun r => hsum r.succ))
          (hnn _) (fun _ => Finset.prod_nonneg fun _ _ => hnn _ _))
    have hts : (∑' y : (r : Fin (K + 1)) → α r, ∏ r : Fin (K + 1), f r (y r)) =
        ∑' p : α 0 × ((r : Fin K) → α r.succ), f 0 p.1 * ∏ r : Fin K, f r.succ (p.2 r) := by
      rw [← e.tsum_eq]; exact tsum_congr fun y => by rw [Fin.prod_univ_succ]; rfl
    rw [hts,
        ← (hsum 0).tsum_mul_tsum hsum_tail
          ((hsum 0).mul_of_nonneg hsum_tail (hnn 0) (fun _ => Finset.prod_nonneg fun _ _ => hnn _ _)),
        ih (fun r => α r.succ) (fun r => f r.succ) (fun r => hnn r.succ) (fun r => hsum r.succ),
        Fin.prod_univ_succ]

set_option maxHeartbeats 4000000 in
theorem iterLevelStream_miss_prob_le {m : Nat} {R : Matrix (Fin m) (Fin m) ℝ} (hdet : R.det ≠ 0)
    (v : Fin m → Int) (hv_ne : v ≠ 0) {p_hit : ℝ} (hp0 : 0 ≤ p_hit) (hp1 : p_hit ≤ 1) :
    ∀ (t N : Nat) (s : ℝ) (_hs : 0 < s) (cs : Fin N → (Fin m → Bool)),
      (∀ c : Fin m → Bool,
        p_hit ≤ ∑' y : { y : Fin m → Int // inCoset c y },
          (gaussRhoR R (s / (Real.sqrt 2) ^ t) y.1 / cosetMassR R (s / (Real.sqrt 2) ^ t) c) *
            ((gaussRhoR R (s / (Real.sqrt 2) ^ t) (y.1 + (2 : Int) • v) +
              gaussRhoR R (s / (Real.sqrt 2) ^ t) (y.1 - (2 : Int) • v)) /
              cosetMassR R (s / (Real.sqrt 2) ^ t) c)) →
      (∑' xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x },
        (if ∃ d ∈ (iterLevelStream t (List.ofFn fun i => (xs i).1)).diffs, d = v ∨ d = -v
         then (0 : ℝ) else 1) * cosetProdPmf R s cs xs) ≤
        (1 - p_hit) ^ (levelPairsLB m N t) := by
  classical
  intro t
  induction t with
  | zero =>
    intro N s hs cs hhit
    simp only [pow_zero, div_one] at hhit
    let pairs := cosetPairing cs
    have hspec := fun xs => cosetPairing_spec cs xs
    have hnd : (pairs.flatMap fun p => [p.1, p.2]).Nodup := by
      have h0 : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x } :=
        fun i => ⟨fun u => if cs i u then 1 else 0, by funext u; unfold parityCoset; cases h : cs i u <;> simp [h]⟩
      exact (hspec h0).2.1
    have hcs_eq : ∀ p ∈ pairs, cs p.1 = cs p.2 := by
      have h0 : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x } :=
        fun i => ⟨fun u => if cs i u then 1 else 0, by funext u; unfold parityCoset; cases h : cs i u <;> simp [h]⟩
      exact (hspec h0).1
    have hP_ge : levelPairsLB m N 0 ≤ pairs.length := by
      have h0 : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x } :=
        fun i => ⟨fun u => if cs i u then 1 else 0, by funext u; unfold parityCoset; cases h : cs i u <;> simp [h]⟩
      have h1 := (iterLevelStream_len_ge (List.ofFn fun i => (h0 i).1) 0).1
      unfold iterLevelStream at h1
      rw [List.length_ofFn, (hspec h0).2.2.2, List.length_map] at h1
      exact h1
    let F : ((r : Fin pairs.length) →
        { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
        { y : Fin m → Int // inCoset (cs (pairs[r].2)) y }) → ℝ := fun yp =>
      ∏ r : Fin pairs.length,
        if halfDiffVec (yp r).1.1 (yp r).2.1 = v ∨ halfDiffVec (yp r).1.1 (yp r).2.1 = -v then 0 else 1
    have hF_eq : ∀ xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x },
        (if ∃ d ∈ (iterLevelStream 0 (List.ofFn fun i => (xs i).1)).diffs, d = v ∨ d = -v
         then (0 : ℝ) else 1) = F (fun r => (xs (pairs[r].1), xs (pairs[r].2))) := by
      intro xs
      unfold iterLevelStream; rw [(hspec xs).2.2.1]
      dsimp only [F]
      by_cases hex : ∃ r : Fin pairs.length,
          halfDiffVec (xs (pairs[r].1)).1 (xs (pairs[r].2)).1 = v ∨
          halfDiffVec (xs (pairs[r].1)).1 (xs (pairs[r].2)).1 = -v
      · have hex' : ∃ d ∈ pairs.map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1), d = v ∨ d = -v := by
          obtain ⟨r, hr⟩ := hex
          exact ⟨halfDiffVec (xs (pairs[r].1)).1 (xs (pairs[r].2)).1,
            List.mem_map.mpr ⟨pairs[r], List.getElem_mem r.isLt, rfl⟩, hr⟩
        rw [if_pos hex']
        obtain ⟨r, hr⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r) (if_pos hr)
      · have hnot : ¬ ∃ d ∈ pairs.map (fun p => halfDiffVec (xs p.1).1 (xs p.2).1), d = v ∨ d = -v := by
          rintro ⟨d, hd, hdv⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
          exact hex ⟨⟨r, hr⟩, hdv⟩
        rw [if_neg hnot]; symm
        exact Finset.prod_eq_one fun r _ => if_neg (fun hr => hex ⟨r, hr⟩)
    simp_rw [hF_eq]
    rw [tsum_cosetProdPmf_pairs hdet hs cs pairs hnd F
      (fun _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
      (fun yp => by dsimp only [F]; calc ∏ r : Fin pairs.length, (if halfDiffVec (yp r).1.1 (yp r).2.1 = v ∨ halfDiffVec (yp r).1.1 (yp r).2.1 = -v then (0 : ℝ) else 1) ≤ ∏ _r : Fin pairs.length, (1 : ℝ) := prod_le_prod_nn _ _ _ (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num)
        _ = 1 := by simp)]
    -- Factor the product over `r : Fin pairs.length`!
    have hsingle : ∀ r : Fin pairs.length,
        (∑' p : { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
            { y : Fin m → Int // inCoset (cs (pairs[r].2)) y },
          (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (0 : ℝ) else 1) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s (cs (pairs[r].1))) *
             (gaussRhoR R s p.2.1 / cosetMassR R s (cs (pairs[r].2))))) ≤ 1 - p_hit := by
      intro r
      have hce : cs (pairs[r].1) = cs (pairs[r].2) := hcs_eq _ (List.getElem_mem r.isLt)
      set c := cs (pairs[r].1)
      have hsum_c : Summable (fun x : { x : Fin m → Int // inCoset c x } =>
          gaussRhoR R s x.1 / cosetMassR R s c) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
      have hone_c : ∑' x : { x : Fin m → Int // inCoset c x }, gaussRhoR R s x.1 / cosetMassR R s c = 1 := by
        rw [tsum_div_const]; exact div_self (cosetMassR_pos hdet hs c).ne'
      -- Transport `pairs[r].2` to `c` via `hce`
      let e2 : { y : Fin m → Int // inCoset (cs (pairs[r].2)) y } ≃ { y : Fin m → Int // inCoset c y } :=
        Equiv.subtypeEquivRight fun _ => by rw [hce]
      let eP := (Equiv.refl { x : Fin m → Int // inCoset c x }).prodCongr e2
      rw [← eP.symm.tsum_eq]
      have hrew_p : ∀ p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y },
          (if halfDiffVec (eP.symm p).1.1 (eP.symm p).2.1 = v ∨ halfDiffVec (eP.symm p).1.1 (eP.symm p).2.1 = -v then (0 : ℝ) else 1) *
            ((gaussRhoR R s (eP.symm p).1.1 / cosetMassR R s c) *
             (gaussRhoR R s (eP.symm p).2.1 / cosetMassR R s (cs (pairs[r].2)))) =
          (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (0 : ℝ) else 1) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c)) := fun p => by
        have hcm_eq : cosetMassR R s (cs (pairs[r].2)) = cosetMassR R s c := by rw [hce]
        rw [hcm_eq]; rfl
      simp_rw [hrew_p]
      have hsum_prod : Summable (fun p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y } =>
          (gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c)) :=
        hsum_c.mul_of_nonneg hsum_c (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
          (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
      have hsum_one : ∑' p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y },
          (gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c) = 1 := by
        rw [← hsum_c.tsum_mul_tsum hsum_c hsum_prod, hone_c, mul_one]
      have hsum_hit : Summable (fun p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y } =>
          (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (1 : ℝ) else 0) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c))) :=
        hsum_prod.of_nonneg_of_le (fun _ => mul_nonneg (by split_ifs <;> norm_num)
          (mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
            (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
          (fun p => by split_ifs <;> nlinarith [div_nonneg (gaussRhoR_pos R s p.1.1).le (cosetMassR_pos hdet hs c).le, div_nonneg (gaussRhoR_pos R s p.2.1).le (cosetMassR_pos hdet hs c).le])
      have hsum_miss : Summable (fun p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y } =>
          (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (0 : ℝ) else 1) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c))) :=
        hsum_prod.of_nonneg_of_le (fun _ => mul_nonneg (by split_ifs <;> norm_num)
          (mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
            (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
          (fun p => by split_ifs <;> nlinarith [div_nonneg (gaussRhoR_pos R s p.1.1).le (cosetMassR_pos hdet hs c).le, div_nonneg (gaussRhoR_pos R s p.2.1).le (cosetMassR_pos hdet hs c).le])
      have hadd1 : (∑' p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y }, (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (0 : ℝ) else 1) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c))) +
          (∑' p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y }, (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (1 : ℝ) else 0) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c))) = 1 := by
        rw [← hsum_miss.tsum_add hsum_hit]
        have heq1 : ∀ p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y },
            (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (0 : ℝ) else 1) *
              ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c)) +
            (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (1 : ℝ) else 0) *
              ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c)) =
            (gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c) := fun p => by
          split_ifs <;> ring
        simp_rw [heq1]; exact hsum_one
      -- Lower-bound the hit sum by `hhit c`!
      have hhit_ge : p_hit ≤ ∑' p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y },
          (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (1 : ℝ) else 0) *
            ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c)) := by
        -- For each `y ∈ 2ℤ^m + c`, the two distinct points `y + 2v` and `y - 2v` both lie in `2ℤ^m + c`
        -- and satisfy `halfDiffVec (y ± 2v) y = ±v`!
        have hin2 : ∀ (y : { y : Fin m → Int // inCoset c y }) (b : Bool),
            inCoset c (if b then y.1 + (2 : Int) • v else y.1 - (2 : Int) • v) := fun y b => by
          funext u
          have hy := congrFun y.2 u
          unfold parityCoset at hy ⊢; cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          · rw [show (y.1 u - 2 * v u) % 2 = y.1 u % 2 by omega]; exact hy
          · rw [show (y.1 u + 2 * v u) % 2 = y.1 u % 2 by omega]; exact hy
        let g : { y : Fin m → Int // inCoset c y } × Bool →
            { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y } :=
          fun q => (⟨if q.2 then q.1.1 + (2 : Int) • v else q.1.1 - (2 : Int) • v, hin2 q.1 q.2⟩, q.1)
        have hg_inj : Function.Injective g := by
          intro ⟨y1, b1⟩ ⟨y2, b2⟩ heq
          have hy : y1 = y2 := (Prod.mk.inj heq).2
          subst hy
          have hx := congrArg Subtype.val (Prod.mk.inj heq).1
          cases b1 <;> cases b2
          · rfl
          · exfalso; apply hv_ne; funext u
            have hu := congrFun hx u; simp [g] at hu; change v u = 0; omega
          · exfalso; apply hv_ne; funext u
            have hu := congrFun hx u; simp [g] at hu; change v u = 0; omega
          · rfl
        have hsum_g : Summable (fun q : { y : Fin m → Int // inCoset c y } × Bool =>
            (gaussRhoR R s (g q).1.1 / cosetMassR R s c) * (gaussRhoR R s (g q).2.1 / cosetMassR R s c)) :=
          hsum_prod.comp_injective hg_inj
        have hge_g : (∑' q : { y : Fin m → Int // inCoset c y } × Bool,
            (gaussRhoR R s (g q).1.1 / cosetMassR R s c) * (gaussRhoR R s (g q).2.1 / cosetMassR R s c)) ≤
            ∑' p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y },
              (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (1 : ℝ) else 0) *
                ((gaussRhoR R s p.1.1 / cosetMassR R s c) * (gaussRhoR R s p.2.1 / cosetMassR R s c)) := by
          refine Summable.tsum_le_tsum_of_inj g hg_inj
            (fun _ _ => mul_nonneg (by split_ifs <;> norm_num)
              (mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
                (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
            (fun ⟨y, b⟩ => ?_) hsum_g hsum_hit
          have hhd : halfDiffVec (g (y, b)).1.1 (g (y, b)).2.1 = v ∨
              halfDiffVec (g (y, b)).1.1 (g (y, b)).2.1 = -v := by
            cases b
            · right; funext u; simp [g, halfDiffVec]; try omega
            · left; funext u; simp [g, halfDiffVec]; try omega
          rw [if_pos hhd, one_mul]
        have hg_eq : (∑' q : { y : Fin m → Int // inCoset c y } × Bool,
            (gaussRhoR R s (g q).1.1 / cosetMassR R s c) * (gaussRhoR R s (g q).2.1 / cosetMassR R s c)) =
            ∑' y : { y : Fin m → Int // inCoset c y },
              (gaussRhoR R s y.1 / cosetMassR R s c) *
                ((gaussRhoR R s (y.1 + (2 : Int) • v) + gaussRhoR R s (y.1 - (2 : Int) • v)) / cosetMassR R s c) := by
          rw [hsum_g.tsum_prod' (fun y => Summable.of_finite)]
          refine tsum_congr fun y => ?_
          rw [tsum_fintype, Fintype.sum_bool]; simp only [g, ↓reduceIte, Bool.false_eq_true]; ring
        exact le_trans (hhit c) (hg_eq ▸ hge_g)
      linarith
    -- Product of `pairs.length` independent factors each `≤ 1 - p_hit`
    have hmul_eq : ∀ yp : (r : Fin pairs.length) →
        { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
        { y : Fin m → Int // inCoset (cs (pairs[r].2)) y },
        F yp * ∏ r : Fin pairs.length,
          (gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
          (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2))) =
        ∏ r : Fin pairs.length,
          (if halfDiffVec (yp r).1.1 (yp r).2.1 = v ∨ halfDiffVec (yp r).1.1 (yp r).2.1 = -v then (0 : ℝ) else 1) *
            ((gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
             (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2)))) := fun yp => by
      dsimp only [F]; exact Finset.prod_mul_distrib.symm
    simp_rw [hmul_eq]
    rw [tsum_prod_fin pairs.length
      (fun r => { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } × { y : Fin m → Int // inCoset (cs (pairs[r].2)) y })
      (fun r p => (if halfDiffVec p.1.1 p.2.1 = v ∨ halfDiffVec p.1.1 p.2.1 = -v then (0 : ℝ) else 1) *
        ((gaussRhoR R s p.1.1 / cosetMassR R s (cs (pairs[r].1))) *
         (gaussRhoR R s p.2.1 / cosetMassR R s (cs (pairs[r].2)))))
      (fun r p => mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
          (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
      (fun r => by
        have h1 : Summable (fun x : { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } =>
            gaussRhoR R s x.1 / cosetMassR R s (cs (pairs[r].1))) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
        have h2 : Summable (fun y : { y : Fin m → Int // inCoset (cs (pairs[r].2)) y } =>
            gaussRhoR R s y.1 / cosetMassR R s (cs (pairs[r].2))) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
        exact (h1.mul_of_nonneg h2 (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
          (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)).of_nonneg_of_le
          (fun _ => mul_nonneg (by split_ifs <;> norm_num)
            (mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
              (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
          (fun p => by
            split_ifs <;> nlinarith [div_nonneg (gaussRhoR_pos R s p.1.1).le (cosetMassR_pos hdet hs (cs (pairs[r].1))).le,
              div_nonneg (gaussRhoR_pos R s p.2.1).le (cosetMassR_pos hdet hs (cs (pairs[r].2))).le]))]
    calc ∏ r : Fin pairs.length, _
        ≤ ∏ _r : Fin pairs.length, (1 - p_hit) :=
          prod_le_prod_nn _ _ _ (fun r _ => tsum_nonneg fun p => mul_nonneg (by split_ifs <;> norm_num)
            (mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
              (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
            (fun r _ => hsingle r)
      _ = (1 - p_hit) ^ pairs.length := by simp
      _ ≤ (1 - p_hit) ^ (levelPairsLB m N 0) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hP_ge
  | succ t ih =>
    intro N s hs cs hhit
    have hs' : 0 < s / Real.sqrt 2 := div_pos hs (Real.sqrt_pos.mpr (by norm_num))
    have hst_eq : s / Real.sqrt 2 / (Real.sqrt 2) ^ t = s / (Real.sqrt 2) ^ (t + 1) := by
      rw [div_div, pow_succ']
    let pairs := cosetPairing cs
    have h0 : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x } :=
      fun i => ⟨fun u => if cs i u then 1 else 0, by funext u; unfold parityCoset; cases h : cs i u <;> simp [h]⟩
    have hspec := fun xs => cosetPairing_spec cs xs
    have hnd := (hspec h0).2.1
    have hcs_eq := (hspec h0).1
    have hP_ge : (N - 2 ^ m) / 2 ≤ pairs.length := by
      have h1 := (iterLevelStream_len_ge (List.ofFn fun i => (h0 i).1) 0).1
      unfold iterLevelStream at h1
      rw [List.length_ofFn, (hspec h0).2.2.2, List.length_map] at h1
      exact h1
    -- Rewrite `iterLevelStream (t + 1)` as `iterLevelStream t` applied to the `pairs.length` averages!
    have hstep_it : ∀ (ys : List (Fin m → Int)),
        iterLevelStream (t + 1) ys = iterLevelStream t (levelStream ys).avgs := by
      clear hst_eq ih hhit
      induction t with
      | zero => intro _; rfl
      | succ k ihk => intro ys; unfold iterLevelStream; rw [ihk ys]
    let Miss : (Fin pairs.length → (Fin m → Int)) → ℝ := fun avgs =>
      if ∃ d ∈ (iterLevelStream t (List.ofFn avgs)).diffs, d = v ∨ d = -v then 0 else 1
    have hMiss_eq : ∀ xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x },
        (if ∃ d ∈ (iterLevelStream (t + 1) (List.ofFn fun i => (xs i).1)).diffs, d = v ∨ d = -v
         then (0 : ℝ) else 1) =
        Miss (fun r => avgVec (xs (pairs[r].1)).1 (xs (pairs[r].2)).1) := by
      intro xs
      rw [hstep_it, (hspec xs).2.2.2]
      dsimp only [Miss]
      have hmap : pairs.map (fun p => avgVec (xs p.1).1 (xs p.2).1) =
          List.ofFn (fun r : Fin pairs.length => avgVec (xs (pairs[r].1)).1 (xs (pairs[r].2)).1) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2; simp only [List.getElem_map, List.getElem_ofFn]; rfl
      rw [hmap]; split_ifs <;> rfl
    have hMiss_tsum : (∑' xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x },
        (if ∃ d ∈ (iterLevelStream (t + 1) (List.ofFn fun i => (xs i).1)).diffs, d = v ∨ d = -v
         then (0 : ℝ) else 1) * cosetProdPmf R s cs xs) =
        ∑' xs : (i : Fin N) → { x : Fin m → Int // inCoset (cs i) x },
          Miss (fun r => avgVec (xs (pairs[r].1)).1 (xs (pairs[r].2)).1) * cosetProdPmf R s cs xs :=
      tsum_congr fun xs => congrArg (· * cosetProdPmf R s cs xs) (hMiss_eq xs)
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq hMiss_tsum) ?_)
    · exact tsum_congr fun xs => by congr 1; split_ifs <;> rfl
    rw [tsum_cosetProdPmf_pairs hdet hs cs pairs hnd
      (fun yp => Miss (fun r => avgVec (yp r).1.1 (yp r).2.1))
      (fun _ => by dsimp only [Miss]; split_ifs <;> norm_num)
      (fun _ => by dsimp only [Miss]; split_ifs <;> norm_num)]
    -- Group each pair `(yp r)` by its average `z r = avgVec (yp r).1 (yp r).2` using `as18_lemma6_uncond_R`!
    let PairT : Fin pairs.length → Type := fun r =>
      { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } ×
      { y : Fin m → Int // inCoset (cs (pairs[r].2)) y }
    let eFib : ((r : Fin pairs.length) → PairT r) ≃
        Σ zs : Fin pairs.length → (Fin m → Int),
          (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = zs r } :=
      { toFun := fun yp => ⟨fun r => avgVec (yp r).1.1 (yp r).2.1, fun r => ⟨yp r, rfl⟩⟩
        invFun := fun q r => (q.2 r).1
        left_inv := fun _ => rfl
        right_inv := fun ⟨zs, pf⟩ => by
          have hzs : (fun r => avgVec (pf r).1.1.1 (pf r).1.2.1) = zs := funext fun r => (pf r).2
          have hsig : ∀ (a b : Fin pairs.length → (Fin m → Int))
              (f : (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = a r })
              (g : (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = b r }),
              a = b → (∀ r, (f r).1 = (g r).1) →
              (⟨a, f⟩ : Σ z : Fin pairs.length → (Fin m → Int), (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = z r }) = ⟨b, g⟩ := by
            rintro a _ f g rfl h; congr 1; funext r; exact Subtype.ext (h r)
          exact hsig _ _ _ _ hzs (fun _ => rfl) }
    -- Weight of fiber over `zs`: product of `as18_lemma6_uncond_R`!
    have hfib_w : ∀ zs : Fin pairs.length → (Fin m → Int),
        (∑' pf : (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = zs r },
          ∏ r : Fin pairs.length,
            (gaussRhoR R s (pf r).1.1.1 / cosetMassR R s (cs (pairs[r].1))) *
            (gaussRhoR R s (pf r).1.2.1 / cosetMassR R s (cs (pairs[r].2)))) =
        ∏ r : Fin pairs.length,
          (gaussRhoR R (s / Real.sqrt 2) (zs r) *
            cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (zs r))) /
            cosetMassR R s (cs (pairs[r].1)) ^ 2) := by
      intro zs
      -- Factor `tsum` over `r : Fin pairs.length`
      rw [tsum_prod_fin pairs.length
        (fun r => { p : PairT r // avgVec p.1.1 p.2.1 = zs r })
        (fun r p => (gaussRhoR R s p.1.1.1 / cosetMassR R s (cs (pairs[r].1))) *
          (gaussRhoR R s p.1.2.1 / cosetMassR R s (cs (pairs[r].2))))
        (fun r p => mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
          (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le))
        (fun r => by
          have h1 : Summable (fun x : { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } =>
              gaussRhoR R s x.1 / cosetMassR R s (cs (pairs[r].1))) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
          have h2 : Summable (fun y : { y : Fin m → Int // inCoset (cs (pairs[r].2)) y } =>
              gaussRhoR R s y.1 / cosetMassR R s (cs (pairs[r].2))) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
          exact (h1.mul_of_nonneg h2 (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
            (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)).subtype _)]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hce : cs (pairs[r].1) = cs (pairs[r].2) := hcs_eq _ (List.getElem_mem r.isLt)
      set c := cs (pairs[r].1)
      let eP : { p : PairT r // avgVec p.1.1 p.2.1 = zs r } ≃
          { p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y } // avgVec p.1.1 p.2.1 = zs r } :=
        { toFun := fun p => ⟨(p.1.1, ⟨p.1.2.1, by rw [hce]; exact p.1.2.2⟩), p.2⟩
          invFun := fun p => ⟨(p.1.1, ⟨p.1.2.1, by rw [← hce]; exact p.1.2.2⟩), p.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← eP.symm.tsum_eq]
      have hrew_r : ∀ p : { p : { x : Fin m → Int // inCoset c x } × { y : Fin m → Int // inCoset c y } // avgVec p.1.1 p.2.1 = zs r },
          (gaussRhoR R s (eP.symm p).1.1.1 / cosetMassR R s c) *
            (gaussRhoR R s (eP.symm p).1.2.1 / cosetMassR R s (cs (pairs[r].2))) =
          (gaussRhoR R s p.1.1.1 * gaussRhoR R s p.1.2.1) / cosetMassR R s c ^ 2 := fun p => by
        have hcm : cosetMassR R s (cs (pairs[r].2)) = cosetMassR R s c := by rw [← hce]
        rw [hcm]; dsimp only [eP, Equiv.coe_fn_symm_mk]; ring
      rw [tsum_congr hrew_r, tsum_div_const, as18_lemma6_uncond_R hdet hs c (zs r)]
    -- Apply `eFib` + `tsum_sigma'` + partition `zs` by `ds r = parityCoset (zs r)`!
    have hsum_all : Summable (fun yp : (r : Fin pairs.length) → PairT r =>
        Miss (fun r => avgVec (yp r).1.1 (yp r).2.1) *
          ∏ r : Fin pairs.length,
            (gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
            (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2)))) := by
      have hprod_sum : Summable (fun yp : (r : Fin pairs.length) → PairT r =>
          ∏ r : Fin pairs.length,
            (gaussRhoR R s (yp r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
            (gaussRhoR R s (yp r).2.1 / cosetMassR R s (cs (pairs[r].2)))) :=
        summable_prod_fin pairs.length PairT
          (fun r p => (gaussRhoR R s p.1.1 / cosetMassR R s (cs (pairs[r].1))) *
            (gaussRhoR R s p.2.1 / cosetMassR R s (cs (pairs[r].2))))
          (fun _ _ => mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
            (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le))
          (fun r => by
            have h1 : Summable (fun x : { x : Fin m → Int // inCoset (cs (pairs[r].1)) x } =>
                gaussRhoR R s x.1 / cosetMassR R s (cs (pairs[r].1))) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
            have h2 : Summable (fun y : { y : Fin m → Int // inCoset (cs (pairs[r].2)) y } =>
                gaussRhoR R s y.1 / cosetMassR R s (cs (pairs[r].2))) := ((summable_gaussRhoR hdet hs).subtype _).div_const _
            exact h1.mul_of_nonneg h2
              (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
              (fun _ => div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le))
      exact hprod_sum.of_nonneg_of_le
        (fun yp => mul_nonneg (by dsimp only [Miss]; split_ifs <;> norm_num)
          (Finset.prod_nonneg fun _ _ => mul_nonneg (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)
            (div_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs _).le)))
        (fun yp => by
          have hnn := Finset.prod_nonneg fun r (_ : r ∈ Finset.univ) => mul_nonneg
            (div_nonneg (gaussRhoR_pos R s (yp r).1.1).le (cosetMassR_pos hdet hs (cs (pairs[r].1))).le)
            (div_nonneg (gaussRhoR_pos R s (yp r).2.1).le (cosetMassR_pos hdet hs (cs (pairs[r].2))).le)
          have hle1 : Miss (fun r => avgVec (yp r).1.1 (yp r).2.1) ≤ 1 := by dsimp only [Miss]; split_ifs <;> norm_num
          nlinarith)
    have hsum_sig := (eFib.symm.summable_iff).mpr hsum_all
    rw [← eFib.symm.tsum_eq]
    have hrew_sig : ∀ q : Σ zs : Fin pairs.length → (Fin m → Int),
          (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = zs r },
        Miss (fun r => avgVec (eFib.symm q r).1.1 (eFib.symm q r).2.1) *
          ∏ r : Fin pairs.length,
            (gaussRhoR R s (eFib.symm q r).1.1 / cosetMassR R s (cs (pairs[r].1))) *
            (gaussRhoR R s (eFib.symm q r).2.1 / cosetMassR R s (cs (pairs[r].2))) =
        Miss q.1 * ∏ r : Fin pairs.length,
          (gaussRhoR R s (q.2 r).1.1.1 / cosetMassR R s (cs (pairs[r].1))) *
          (gaussRhoR R s (q.2 r).1.2.1 / cosetMassR R s (cs (pairs[r].2))) := by
      rintro ⟨zs, pf⟩
      have havg : (fun r => avgVec (eFib.symm ⟨zs, pf⟩ r).1.1 (eFib.symm ⟨zs, pf⟩ r).2.1) = zs :=
        funext fun r => (pf r).2
      rw [havg]; rfl
    have hsum_sig' : Summable (fun q : Σ zs : Fin pairs.length → (Fin m → Int),
          (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = zs r } =>
        Miss q.1 * ∏ r : Fin pairs.length,
          (gaussRhoR R s (q.2 r).1.1.1 / cosetMassR R s (cs (pairs[r].1))) *
          (gaussRhoR R s (q.2 r).1.2.1 / cosetMassR R s (cs (pairs[r].2)))) :=
      hsum_sig.congr hrew_sig
    simp_rw [hrew_sig]
    have hfib_sum : ∀ zs : Fin pairs.length → (Fin m → Int),
        Summable (fun pf : (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = zs r } =>
          Miss zs * ∏ r : Fin pairs.length,
            (gaussRhoR R s (pf r).1.1.1 / cosetMassR R s (cs (pairs[r].1))) *
            (gaussRhoR R s (pf r).1.2.1 / cosetMassR R s (cs (pairs[r].2)))) := fun zs =>
      hsum_sig'.comp_injective (i := fun pf => (⟨zs, pf⟩ : Σ zs' : Fin pairs.length → (Fin m → Int),
        (r : Fin pairs.length) → { p : PairT r // avgVec p.1.1 p.2.1 = zs' r })) (fun _ _ h => by cases h; rfl)
    rw [hsum_sig'.tsum_sigma' hfib_sum]
    simp_rw [tsum_mul_left, hfib_w]
    -- Now partition `zs : Fin pairs.length → (Fin m → Int)` by `ds r = parityCoset (zs r)`!
    let eCos : (Σ ds : Fin pairs.length → (Fin m → Bool),
          (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z }) ≃
        (Fin pairs.length → (Fin m → Int)) :=
      { toFun := fun q r => (q.2 r).1
        invFun := fun zs => ⟨fun r => parityCoset (zs r), fun r => ⟨zs r, rfl⟩⟩
        left_inv := fun ⟨ds, zf⟩ => by
          have hds : (fun r => parityCoset (zf r).1) = ds := funext fun r => (zf r).2
          have hsig : ∀ (a b : Fin pairs.length → (Fin m → Bool))
              (f : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (a r) z })
              (g : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (b r) z }),
              a = b → (∀ r, (f r).1 = (g r).1) →
              (⟨a, f⟩ : Σ c : Fin pairs.length → (Fin m → Bool), (r : Fin pairs.length) → { z : Fin m → Int // inCoset (c r) z }) = ⟨b, g⟩ := by
            rintro a _ f g rfl h; congr 1; funext r; exact Subtype.ext (h r)
          exact hsig _ _ _ _ hds (fun _ => rfl)
        right_inv := fun _ => rfl }
    let cosW : (Fin pairs.length → (Fin m → Bool)) → ℝ := fun ds =>
      ∏ r : Fin pairs.length,
        (cosetMassR R (s / Real.sqrt 2) (ds r) *
          cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (ds r)) /
          cosetMassR R s (cs (pairs[r].1)) ^ 2)
    have hcosW_sum : ∑ ds : Fin pairs.length → (Fin m → Bool), cosW ds = 1 := by
      simp only [cosW]
      rw [← Fintype.prod_sum (fun (r : Fin pairs.length) (c : Fin m → Bool) =>
        cosetMassR R (s / Real.sqrt 2) c *
          cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) c) /
          cosetMassR R s (cs (pairs[r].1)) ^ 2)]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [← Finset.sum_div, ← cosetMassR_sq_eq_sum hdet hs (cs (pairs[r].1))]
      exact div_self (sq_pos_of_pos (cosetMassR_pos hdet hs _)).ne'
    have hsum_cos : Summable (fun q : Σ ds : Fin pairs.length → (Fin m → Bool),
          (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z } =>
        Miss (fun r => (q.2 r).1) * ∏ r : Fin pairs.length,
          (gaussRhoR R (s / Real.sqrt 2) (q.2 r).1 *
            cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (q.2 r).1)) /
            cosetMassR R s (cs (pairs[r].1)) ^ 2)) := by
      refine (summable_sigma_of_nonneg (f := fun q : Σ ds : Fin pairs.length → (Fin m → Bool),
          (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z } =>
        Miss (fun r => (q.2 r).1) * ∏ r : Fin pairs.length,
          (gaussRhoR R (s / Real.sqrt 2) (q.2 r).1 *
            cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (q.2 r).1)) /
            cosetMassR R s (cs (pairs[r].1)) ^ 2))
        (fun q => mul_nonneg (by dsimp only [Miss]; split_ifs <;> norm_num)
          (Finset.prod_nonneg fun r _ => div_nonneg (mul_nonneg (gaussRhoR_pos _ _ _).le (cosetMassR_pos hdet hs' _).le) (sq_nonneg _)))).mpr
        ⟨fun ds => ?_, Summable.of_finite⟩
      have hrew_d : ∀ zf : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
          Miss (fun r => (zf r).1) * ∏ r : Fin pairs.length,
            (gaussRhoR R (s / Real.sqrt 2) (zf r).1 *
              cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (zf r).1)) /
              cosetMassR R s (cs (pairs[r].1)) ^ 2) =
          cosW ds * (Miss (fun r => (zf r).1) * cosetProdPmf R (s / Real.sqrt 2) ds zf) := fun zf => by
        dsimp only [cosW, cosetProdPmf]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        rw [(zf r).2]
        have hne := (cosetMassR_pos hdet hs' (ds r)).ne'
        field_simp [hne]
      exact (((summable_cosetProdPmf hdet hs' ds).1.of_nonneg_of_le
        (fun zf => mul_nonneg (by dsimp only [Miss]; split_ifs <;> norm_num) (cosetProdPmf_nonneg hdet hs' ds zf))
        (fun zf => by have := cosetProdPmf_nonneg hdet hs' ds zf; have : Miss (fun r => (zf r).1) ≤ 1 := (by dsimp only [Miss]; split_ifs <;> norm_num); nlinarith)).mul_left (cosW ds)).congr
        (fun zf => (hrew_d zf).symm)
    rw [← eCos.tsum_eq]
    have hfib_cos : ∀ ds : Fin pairs.length → (Fin m → Bool),
        Summable (fun zf : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z } =>
          Miss (fun r => (zf r).1) * ∏ r : Fin pairs.length,
            (gaussRhoR R (s / Real.sqrt 2) (zf r).1 *
              cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (zf r).1)) /
              cosetMassR R s (cs (pairs[r].1)) ^ 2)) := fun ds =>
      hsum_cos.comp_injective (i := fun zf => (⟨ds, zf⟩ : Σ ds' : Fin pairs.length → (Fin m → Bool),
        (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds' r) z })) (fun _ _ h => by cases h; rfl)
    have heq_cos : (∑' q : Σ ds : Fin pairs.length → (Fin m → Bool),
          (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
        Miss (eCos q) * ∏ r : Fin pairs.length,
          (gaussRhoR R (s / Real.sqrt 2) (eCos q r) *
            cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (eCos q r))) /
            cosetMassR R s (cs (pairs[r].1)) ^ 2)) =
        ∑ ds : Fin pairs.length → (Fin m → Bool),
          ∑' zf : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
            Miss (fun r => (zf r).1) * ∏ r : Fin pairs.length,
              (gaussRhoR R (s / Real.sqrt 2) (zf r).1 *
                cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (zf r).1)) /
                cosetMassR R s (cs (pairs[r].1)) ^ 2) := by
      rw [show (∑' q : Σ ds : Fin pairs.length → (Fin m → Bool),
          (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
        Miss (eCos q) * ∏ r : Fin pairs.length,
          (gaussRhoR R (s / Real.sqrt 2) (eCos q r) *
            cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (eCos q r))) /
            cosetMassR R s (cs (pairs[r].1)) ^ 2)) =
        ∑' q : Σ ds : Fin pairs.length → (Fin m → Bool),
          (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
        Miss (fun r => (q.2 r).1) * ∏ r : Fin pairs.length,
          (gaussRhoR R (s / Real.sqrt 2) (q.2 r).1 *
            cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (q.2 r).1)) /
            cosetMassR R s (cs (pairs[r].1)) ^ 2) from rfl]
      rw [hsum_cos.tsum_sigma' hfib_cos, tsum_fintype]
    rw [heq_cos]
    have hterm_le : ∀ ds : Fin pairs.length → (Fin m → Bool),
        (∑' zf : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
          Miss (eCos ⟨ds, zf⟩) * ∏ r : Fin pairs.length,
            (gaussRhoR R (s / Real.sqrt 2) (eCos ⟨ds, zf⟩ r) *
              cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (eCos ⟨ds, zf⟩ r))) /
              cosetMassR R s (cs (pairs[r].1)) ^ 2)) ≤
        cosW ds * (1 - p_hit) ^ (levelPairsLB m N (t + 1)) := by
      intro ds
      have hrew_d : ∀ zf : (r : Fin pairs.length) → { z : Fin m → Int // inCoset (ds r) z },
          Miss (eCos ⟨ds, zf⟩) * ∏ r : Fin pairs.length,
            (gaussRhoR R (s / Real.sqrt 2) (eCos ⟨ds, zf⟩ r) *
              cosetMassR R (s / Real.sqrt 2) (xorCoset (cs (pairs[r].1)) (parityCoset (eCos ⟨ds, zf⟩ r))) /
              cosetMassR R s (cs (pairs[r].1)) ^ 2) =
          cosW ds * (Miss (fun r => (zf r).1) * cosetProdPmf R (s / Real.sqrt 2) ds zf) := fun zf => by
        dsimp only [cosW, cosetProdPmf, eCos, Equiv.coe_fn_mk]
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun r _ => ?_
        rw [(zf r).2]
        have hne := (cosetMassR_pos hdet hs' (ds r)).ne'
        field_simp [hne]
      simp_rw [hrew_d]
      rw [tsum_mul_left]
      have hih := ih pairs.length (s / Real.sqrt 2) hs' ds (by simp_rw [hst_eq]; exact hhit)
      have hpow : (1 - p_hit) ^ (levelPairsLB m pairs.length t) ≤ (1 - p_hit) ^ (levelPairsLB m N (t + 1)) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (levelPairsLB_mono hP_ge t)
      have hcw_nn : 0 ≤ cosW ds := Finset.prod_nonneg fun r _ =>
        div_nonneg (mul_nonneg (cosetMassR_pos hdet hs' _).le (cosetMassR_pos hdet hs' _).le) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_trans hih hpow) hcw_nn
    calc ∑ ds : Fin pairs.length → (Fin m → Bool), _
        ≤ ∑ ds : Fin pairs.length → (Fin m → Bool), cosW ds * (1 - p_hit) ^ (levelPairsLB m N (t + 1)) :=
          Finset.sum_le_sum fun ds _ => hterm_le ds
      _ = (∑ ds : Fin pairs.length → (Fin m → Bool), cosW ds) * (1 - p_hit) ^ (levelPairsLB m N (t + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - p_hit) ^ (levelPairsLB m N (t + 1)) := by rw [hcosW_sum, one_mul]

/-- **Unconditional Ideal `D_{Λ, s0}` Hit Probability for `K` i.i.d. Draws**:
Partitioning `xs : Fin K → (Fin m → Int)` by `cs i = parityCoset (xs i)` yields
`1 - exp(-p_hit * levelPairsLB m K t) ≤ Pr_{xs ~ D_{Λ, s0}^K}[∃ d ∈ (iterLevelStream t xs).diffs, d = ±v]`. -/
theorem iid_iterLevelStream_hit_prob_ge {m K t : Nat} {R : Matrix (Fin m) (Fin m) ℝ}
    (hdet : R.det ≠ 0) {s0 : ℝ} (hs0 : 0 < s0) (v : Fin m → Int) (hv_ne : v ≠ 0)
    {p_hit : ℝ} (hp0 : 0 ≤ p_hit) (hp1 : p_hit ≤ 1)
    (hhit : ∀ c : Fin m → Bool,
      p_hit ≤ ∑' y : { y : Fin m → Int // inCoset c y },
        (gaussRhoR R (s0 / (Real.sqrt 2) ^ t) y.1 / cosetMassR R (s0 / (Real.sqrt 2) ^ t) c) *
          ((gaussRhoR R (s0 / (Real.sqrt 2) ^ t) (y.1 + (2 : Int) • v) +
            gaussRhoR R (s0 / (Real.sqrt 2) ^ t) (y.1 - (2 : Int) • v)) /
            cosetMassR R (s0 / (Real.sqrt 2) ^ t) c)) :
    let Z_L := ∑' x : Fin m → Int, gaussRhoR R s0 x
    1 - Real.exp (-p_hit * (levelPairsLB m K t : ℝ)) ≤
      ∑' xs : Fin K → (Fin m → Int),
        if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
        then ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L
        else 0 := by
  classical
  intro Z_L
  have hsum_g := summable_gaussRhoR hdet hs0
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRhoR_pos R s0 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRhoR_pos _ _ _).le)
  let eCos : (Σ cs : Fin K → (Fin m → Bool),
        (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x }) ≃
      (Fin K → (Fin m → Int)) :=
    { toFun := fun q i => (q.2 i).1
      invFun := fun xs => ⟨fun i => parityCoset (xs i), fun i => ⟨xs i, rfl⟩⟩
      left_inv := fun ⟨cs, xf⟩ => by
        have hcs : (fun i => parityCoset (xf i).1) = cs := funext fun i => (xf i).2
        have hsig : ∀ (a b : Fin K → (Fin m → Bool))
            (f : (i : Fin K) → { x : Fin m → Int // inCoset (a i) x })
            (g : (i : Fin K) → { x : Fin m → Int // inCoset (b i) x }),
            a = b → (∀ i, (f i).1 = (g i).1) →
            (⟨a, f⟩ : Σ c : Fin K → (Fin m → Bool), (i : Fin K) → { x : Fin m → Int // inCoset (c i) x }) = ⟨b, g⟩ := by
          rintro a _ f g rfl h; congr 1; funext i; exact Subtype.ext (h i)
        exact hsig _ _ _ _ hcs (fun _ => rfl)
      right_inv := fun _ => rfl }
  have hZ_sum : ∑ c : Fin m → Bool, cosetMassR R s0 c = Z_L := by
    let e1 : (Σ c : Fin m → Bool, { x : Fin m → Int // inCoset c x }) ≃ (Fin m → Int) :=
      { toFun := fun q => q.2.1, invFun := fun x => ⟨parityCoset x, ⟨x, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, h⟩⟩ => by cases h; rfl, right_inv := fun _ => rfl }
    have hs1 := (e1.summable_iff).mpr hsum_g
    unfold cosetMassR
    calc ∑ c : Fin m → Bool, ∑' x : { x : Fin m → Int // inCoset c x }, gaussRhoR R s0 x.1
        = ∑' c : Fin m → Bool, ∑' x : { x : Fin m → Int // inCoset c x }, gaussRhoR R s0 x.1 := (tsum_fintype _).symm
      _ = ∑' q : Σ c : Fin m → Bool, { x : Fin m → Int // inCoset c x }, gaussRhoR R s0 (e1 q) :=
          (hs1.tsum_sigma' (fun _ => hsum_g.subtype _)).symm
      _ = Z_L := e1.tsum_eq _
  let cosW : (Fin K → (Fin m → Bool)) → ℝ := fun cs => ∏ i : Fin K, cosetMassR R s0 (cs i) / Z_L
  have hcosW_sum : ∑ cs : Fin K → (Fin m → Bool), cosW cs = 1 := by
    simp only [cosW]
    rw [← Fintype.prod_sum (fun (_ : Fin K) (c : Fin m → Bool) => cosetMassR R s0 c / Z_L)]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [← Finset.sum_div, hZ_sum, div_self hZL_pos.ne']
  have hprod_sum_one : Summable (fun xs : Fin K → (Fin m → Int) => ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) ∧
      (∑' xs : Fin K → (Fin m → Int), ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) = 1 := by
    have hrew : ∀ q : Σ cs : Fin K → (Fin m → Bool), (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
        (∏ i : Fin K, gaussRhoR R s0 (eCos q i) / Z_L) = cosW q.1 * cosetProdPmf R s0 q.1 q.2 := by
      rintro ⟨cs, xf⟩; dsimp only [cosW, cosetProdPmf, eCos, Equiv.coe_fn_mk]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne := (cosetMassR_pos hdet hs0 (cs i)).ne'
      field_simp [hne, hZL_pos.ne']
    have hs_sig2 : Summable (fun q : Σ cs : Fin K → (Fin m → Bool),
          (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x } =>
        cosW q.1 * cosetProdPmf R s0 q.1 q.2) := by
      refine (summable_sigma_of_nonneg (f := fun q : Σ cs : Fin K → (Fin m → Bool),
          (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x } =>
        cosW q.1 * cosetProdPmf R s0 q.1 q.2) (fun q => mul_nonneg
          (Finset.prod_nonneg fun _ _ => div_nonneg (cosetMassR_pos hdet hs0 _).le hZL_pos.le)
          (cosetProdPmf_nonneg hdet hs0 q.1 q.2))).mpr ⟨?_, Summable.of_finite⟩
      intro cs; exact (summable_cosetProdPmf hdet hs0 cs).1.mul_left (cosW cs)
    have hs_sig : Summable (fun q : Σ cs : Fin K → (Fin m → Bool),
          (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x } =>
        ∏ i : Fin K, gaussRhoR R s0 (eCos q i) / Z_L) :=
      hs_sig2.congr fun q => (hrew q).symm
    refine ⟨(eCos.summable_iff).mp hs_sig, ?_⟩
    calc (∑' xs : Fin K → (Fin m → Int), ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L)
        = ∑' q : Σ cs : Fin K → (Fin m → Bool), (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
            ∏ i : Fin K, gaussRhoR R s0 (eCos q i) / Z_L := (eCos.tsum_eq _).symm
      _ = ∑' q : Σ cs : Fin K → (Fin m → Bool), (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
            cosW q.1 * cosetProdPmf R s0 q.1 q.2 := tsum_congr hrew
      _ = ∑' cs : Fin K → (Fin m → Bool), ∑' xf : (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
            cosW cs * cosetProdPmf R s0 cs xf :=
          hs_sig2.tsum_sigma' (fun cs => (summable_cosetProdPmf hdet hs0 cs).1.mul_left (cosW cs))
      _ = ∑ cs : Fin K → (Fin m → Bool), ∑' xf : (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
            cosW cs * cosetProdPmf R s0 cs xf := tsum_fintype _
      _ = ∑ cs : Fin K → (Fin m → Bool), cosW cs := Finset.sum_congr rfl fun cs _ => by
            rw [tsum_mul_left, (summable_cosetProdPmf hdet hs0 cs).2, mul_one]
      _ = 1 := hcosW_sum
  -- Compute miss probability ≤ (1 - p_hit)^(levelPairsLB m K t) ≤ exp(...)
  have hmiss_le : (∑' xs : Fin K → (Fin m → Int),
      if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
      then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) ≤
      (1 - p_hit) ^ (levelPairsLB m K t) := by
    have hs_miss : Summable (fun xs : Fin K → (Fin m → Int) =>
        if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
        then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) :=
      hprod_sum_one.1.of_nonneg_of_le
        (fun xs => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le])
        (fun xs => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le; exact le_rfl])
    have hs_sig : Summable (fun q : Σ cs : Fin K → (Fin m → Bool), (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x } =>
        if (∃ d ∈ (iterLevelStream t (List.ofFn (eCos q))).diffs, d = v ∨ d = -v)
        then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (eCos q i) / Z_L) :=
      (eCos.summable_iff).mpr hs_miss
    rw [← eCos.tsum_eq, hs_sig.tsum_sigma' (fun cs => hs_sig.comp_injective (i := fun xf => ⟨cs, xf⟩) (fun _ _ h => by cases h; rfl)), tsum_fintype]
    have hterm : ∀ cs : Fin K → (Fin m → Bool),
        (∑' xf : (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
          if (∃ d ∈ (iterLevelStream t (List.ofFn fun i => (xf i).1)).diffs, d = v ∨ d = -v)
          then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xf i).1 / Z_L) ≤
        cosW cs * (1 - p_hit) ^ (levelPairsLB m K t) := by
      intro cs
      have hrew : ∀ xf : (i : Fin K) → { x : Fin m → Int // inCoset (cs i) x },
          (if (∃ d ∈ (iterLevelStream t (List.ofFn fun i => (xf i).1)).diffs, d = v ∨ d = -v)
           then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xf i).1 / Z_L) =
          cosW cs * ((if ∃ d ∈ (iterLevelStream t (List.ofFn fun i => (xf i).1)).diffs, d = v ∨ d = -v
            then (0 : ℝ) else 1) * cosetProdPmf R s0 cs xf) := fun xf => by
        split_ifs
        · ring
        · rw [one_mul]; dsimp only [cosW, cosetProdPmf]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne := (cosetMassR_pos hdet hs0 (cs i)).ne'
          field_simp [hne, hZL_pos.ne']
      simp_rw [hrew, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (iterLevelStream_miss_prob_le hdet v hv_ne hp0 hp1 t K s0 hs0 cs hhit)
        (Finset.prod_nonneg fun _ _ => div_nonneg (cosetMassR_pos hdet hs0 _).le hZL_pos.le)
    calc ∑ cs : Fin K → (Fin m → Bool), _
        ≤ ∑ cs : Fin K → (Fin m → Bool), cosW cs * (1 - p_hit) ^ (levelPairsLB m K t) :=
          Finset.sum_le_sum fun cs _ => hterm cs
      _ = (∑ cs : Fin K → (Fin m → Bool), cosW cs) * (1 - p_hit) ^ (levelPairsLB m K t) :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - p_hit) ^ (levelPairsLB m K t) := by rw [hcosW_sum, one_mul]
  have hs_hit : Summable (fun xs : Fin K → (Fin m → Int) =>
      if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
      then ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L else 0) :=
    hprod_sum_one.1.of_nonneg_of_le
      (fun xs => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le; exact le_rfl])
      (fun xs => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le])
  have hs_miss : Summable (fun xs : Fin K → (Fin m → Int) =>
      if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
      then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) :=
    hprod_sum_one.1.of_nonneg_of_le
      (fun xs => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le])
      (fun xs => by split_ifs <;> [exact Finset.prod_nonneg fun _ _ => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le; exact le_rfl])
  have hadd1 : (∑' xs, if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
        then ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L else 0) +
      (∑' xs, if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
        then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) = 1 := by
    rw [← hs_hit.tsum_add hs_miss]
    have h1 : ∀ xs : Fin K → (Fin m → Int),
        (if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
         then ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L else 0) +
        (if (∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v)
         then (0 : ℝ) else ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L) =
        ∏ i : Fin K, gaussRhoR R s0 (xs i) / Z_L := fun xs => by split_ifs <;> ring
    simp_rw [h1]; exact hprod_sum_one.2
  have hexp := one_sub_pow_le_exp hp0 hp1 (levelPairsLB m K t)
  linarith

-- =====================================================================
-- 4. L1 Transfer from `drawIID` to `oracleLadder` & Multi-Ladder Monotonicity
-- =====================================================================

/-- Exact equivalence: `oracleLadder` is `drawIID (rv64KleinSample ...)` followed by `List.foldl oraclePush`. -/
theorem oracleLadder_eq_drawIID_bind (D : Nat → Int) (MU : Nat → Nat → Int)
    (pi pos m : Nat) (hm : m ≤ AS18_BETA) :
    ∀ (K : Nat) (st : OracleState m),
      oracleLadder D MU pi pos m hm K st =
        (drawIID (rv64KleinSample D MU pi pos m) K >>= fun xs =>
          pure ((List.ofFn xs).foldl (oraclePush D MU pos m hm AS18_T) st)) := by
  intro K
  induction K with
  | zero =>
    intro st; simp [oracleLadder, drawIID]
  | succ K ih =>
    intro st
    unfold oracleLadder drawIID
    rw [bind_assoc]
    refine bind_congr fun x => ?_
    rw [ih (oraclePush D MU pos m hm AS18_T st x), bind_assoc]
    refine bind_congr fun xs => ?_
    rw [pure_bind, List.ofFn_succ, List.foldl_cons]; simp only [Fin.cons_zero, Fin.cons_succ]

/-- L1-distance bound for `K` i.i.d. draws (`drawIID comp K` vs product PMF `∏ i, q (xs i)`). -/
theorem l1_drawIID_le {α : Type} (comp : ProbComp α) (q : α → ℝ)
    (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : Summable q) (hq_one : ∑' x, q x = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hl1 : ∑' x, |compPmf comp x - q x| ≤ ε) :
    ∀ K : Nat,
      ∑' xs : Fin K → α, |compPmf (drawIID comp K) xs - ∏ i : Fin K, q (xs i)| ≤ (K : ℝ) * ε := by
  classical
  intro K
  induction K with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.prod_empty, tsum_fintype]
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
        rw [OracleComp.prEvent_bind_eq_tsum]
        by_cases hx : x = xs 0
        · subst hx; rw [if_pos rfl]
          congr 1
          have h2 : ∀ ys : Fin K → α,
              Pr{let r ← (pure (Fin.cons (xs 0) ys) : ProbComp (Fin (K + 1) → α))}[r = xs] =
              if ys = fun i => xs i.succ then 1 else 0 := fun ys => by
            rw [prEvent_pure]
            have hiff : Fin.cons (xs 0) ys = xs ↔ ys = fun i => xs i.succ := by
              constructor
              · intro h; funext i; have := congrFun h i.succ; simpa using this
              · intro h; subst h; funext i; refine Fin.cases rfl (fun _ => rfl) i
            simp [hiff]
          simp_rw [h2]
          rw [tsum_eq_single (fun i => xs i.succ) (fun ys hne => by simp [hne])]
          simp
        · rw [if_neg hx]
          have h0 : ∀ ys : Fin K → α,
              Pr{let r ← (pure (Fin.cons x ys) : ProbComp (Fin (K + 1) → α))}[r = xs] = 0 := fun ys => by
            rw [prEvent_pure]
            have hne : Fin.cons x ys ≠ xs := fun h => hx (by simpa using congrFun h 0)
            simp [hne]
          simp_rw [h0, mul_zero, tsum_zero, mul_zero]
      simp_rw [hterm]
      rw [tsum_eq_single (xs 0) (fun x hne => if_neg hne), if_pos rfl, ENNReal.toReal_mul]
    rw [← e.symm.tsum_eq]
    have hrew : ∀ p : α × (Fin K → α),
        |compPmf (drawIID comp (K + 1)) (e.symm p) - ∏ i : Fin (K + 1), q (e.symm p i)| =
        |compPmf comp p.1 * compPmf (drawIID comp K) p.2 - q p.1 * ∏ i : Fin K, q (p.2 i)| := fun ⟨x, ys⟩ => by
      rw [hpmf, Fin.prod_univ_succ]; rfl
    simp_rw [hrew]
    have hsum_qK : Summable (fun ys : Fin K → α => ∏ i : Fin K, q (ys i)) := by
      clear ih e hpmf hrew
      induction K with
      | zero => exact Summable.of_finite
      | succ K' ih' =>
        let e' : (Fin (K' + 1) → α) ≃ α × (Fin K' → α) :=
          { toFun := fun ys => (ys 0, fun i => ys i.succ), invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun ys => by funext i; refine Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨_, _⟩ => rfl }
        have hrew' : (fun ys : Fin (K' + 1) → α => ∏ i : Fin (K' + 1), q (ys i)) =
            (fun p : α × (Fin K' → α) => q p.1 * ∏ i : Fin K', q (p.2 i)) ∘ e' := by
          funext ys; simp only [Function.comp_apply, Fin.prod_univ_succ]; rfl
        rw [hrew']
        exact (e'.summable_iff).mpr (hq_sum.mul_of_nonneg ih' hq_nn (fun _ => Finset.prod_nonneg fun _ _ => hq_nn _))
    have hsum_prod : Summable (fun p : α × (Fin K → α) =>
        |compPmf comp p.1 * compPmf (drawIID comp K) p.2 - q p.1 * ∏ i : Fin K, q (p.2 i)|) := by
      have h1 := (summable_compPmf comp).mul_of_nonneg (summable_compPmf (drawIID comp K))
        (compPmf_nonneg comp) (compPmf_nonneg _)
      have h2 := hq_sum.mul_of_nonneg hsum_qK hq_nn (fun _ => Finset.prod_nonneg fun _ _ => hq_nn _)
      exact (h1.add h2).of_nonneg_of_le (fun _ => abs_nonneg _) fun p => by
        have := abs_sub (compPmf comp p.1 * compPmf (drawIID comp K) p.2) (q p.1 * ∏ i : Fin K, q (p.2 i))
        rw [abs_of_nonneg (mul_nonneg (compPmf_nonneg _ _) (compPmf_nonneg _ _)),
            abs_of_nonneg (mul_nonneg (hq_nn _) (Finset.prod_nonneg fun _ _ => hq_nn _))] at this
        exact this
    rw [hsum_prod.tsum_prod' (fun x => hsum_prod.comp_injective (i := fun ys : Fin K → α => (x, ys)) (fun _ _ h => (Prod.mk.inj h).2))]
    have hbind := l1_bind_le (compPmf comp) q (fun _ => compPmf (drawIID comp K)) (fun _ ys => ∏ i : Fin K, q (ys i))
      (compPmf_nonneg comp) hq_nn (fun _ => compPmf_nonneg _) (fun _ _ => Finset.prod_nonneg fun _ _ => hq_nn _)
      (summable_compPmf comp) hq_sum hq_one (fun _ => summable_compPmf _) (fun _ => hsum_qK)
      (fun _ => tsum_compPmf_eq_one _) (mul_nonneg (Nat.cast_nonneg K) hε) hl1 (fun _ => ih)
    push_cast; linarith

/-- Pure monotonicity: `oraclePush` never increases `bestNorm`. -/
theorem oraclePush_bestNorm_le (D : Nat → Int) (MU : Nat → Nat → Int)
    (pos m : Nat) (hm : m ≤ AS18_BETA) :
    ∀ (rem : Nat) (st : OracleState m) (cur : Fin m → Int),
      (oraclePush D MU pos m hm rem st cur).bestNorm ≤ st.bestNorm := by
  intro rem
  induction rem with
  | zero => intro st _; exact le_rfl
  | succ rem ih =>
    intro st cur
    unfold oraclePush; dsimp only
    split_ifs with hlvl
    · have hcidx : cosetIdx m cur < 2 ^ AS18_BETA :=
        lt_of_lt_of_le (cosetIdx_lt cur) (Nat.pow_le_pow_right (by decide) hm)
      cases st.table ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ with
      | none => exact le_rfl
      | some slot =>
        dsimp only
        have h2 : (if (∃ u : Fin m, (slot u - cur u) / 2 ≠ 0) ∧
              as18ProjNorm MU D pos m (fun u => (slot u - cur u) / 2) < st.bestNorm then
            { st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ none with
              found := true,
              bestNorm := as18ProjNorm MU D pos m (fun u => (slot u - cur u) / 2),
              bestC := fun u => (slot u - cur u) / 2 }
          else st.setSlot ⟨AS18_T - (rem + 1), hlvl⟩ ⟨cosetIdx m cur, hcidx⟩ none).bestNorm ≤ st.bestNorm := by
          split_ifs with h <;> [exact le_of_lt h.2; exact le_rfl]
        exact le_trans (ih _ _) h2
    · exact le_rfl

/-- Monotonicity across ladders: if `st.bestNorm ≤ B` holds before `oracleLadders`, it holds
with probability 1 after `oracleLadders`. -/
theorem oracleLadders_preserves_bestNorm (D : Nat → Int) (MU : Nat → Nat → Int)
    (pos m : Nat) (hm : m ≤ AS18_BETA) (B : Int) :
    ∀ (L pi : Nat) (st : OracleState m),
      st.bestNorm ≤ B →
      Pr{let stf ← oracleLadders D MU pos m hm L pi st}[stf.bestNorm ≤ B] = 1 := by
  have hlad_pres : ∀ (pi K : Nat) (st : OracleState m),
      st.bestNorm ≤ B →
      Pr{let stf ← oracleLadder D MU pi pos m hm K st}[stf.bestNorm ≤ B] = 1 := by
    intro pi K
    induction K with
    | zero => intro st hst; simp [oracleLadder, prEvent_pure, hst]
    | succ K ih =>
      intro st hst
      simp only [oracleLadder]
      rw [OracleComp.prEvent_bind_eq_tsum]
      have h1 : ∀ x : Fin m → Int,
          Pr{let stf ← oracleLadder D MU pi pos m hm K (oraclePush D MU pos m hm AS18_T st x)}[stf.bestNorm ≤ B] = 1 := fun x =>
        ih _ (le_trans (oraclePush_bestNorm_le D MU pos m hm AS18_T st x) hst)
      simp_rw [h1, mul_one]
      exact OracleComp.tsum_prEvent_eq_one _
  intro L
  induction L with
  | zero => intro pi st hst; simp [oracleLadders, prEvent_pure, hst]
  | succ L ih =>
    intro pi st hst
    simp only [oracleLadders]
    rw [OracleComp.prEvent_bind_eq_tsum]
    have hstep : ∀ st' : OracleState m,
        Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[y = st'] *
          Pr{let stf ← oracleLadders D MU pos m hm L (oracleScalePi pi) st'}[stf.bestNorm ≤ B] =
        if st'.bestNorm ≤ B then Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[y = st'] else 0 := by
      intro st'
      by_cases h : st'.bestNorm ≤ B
      · rw [if_pos h, ih _ st' h, mul_one]
      · rw [if_neg h]
        have hzero : Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[y = st'] = 0 := by
          -- Follows from `hlad_pres`: sum over `¬ (y.bestNorm ≤ B)` is 0!
          have h1 := hlad_pres pi AS18_ORACLE_K st.clearTable hst
          rw [OracleComp.prEvent_eq_tsum_ite] at h1
          have htot := OracleComp.tsum_prEvent_eq_one (oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable)
          have hsum_add : (∑' y, if y.bestNorm ≤ B then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0) +
              (∑' y, if ¬ (y.bestNorm ≤ B) then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0) = 1 := by
            rw [← ENNReal.tsum_add]
            exact (tsum_congr fun y => by by_cases hy : y.bestNorm ≤ B <;> simp [hy]).trans htot
          rw [h1] at hsum_add
          have h0 : (∑' y, if ¬ (y.bestNorm ≤ B) then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0) = 0 :=
            ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum_add)
          have hle := ENNReal.le_tsum st' (f := fun y => if ¬ (y.bestNorm ≤ B) then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0)
          rw [if_pos h, h0] at hle
          exact le_antisymm hle bot_le
        rw [hzero, zero_mul]
    simp_rw [hstep]
    rw [← OracleComp.prEvent_eq_tsum_ite]
    exact hlad_pres pi AS18_ORACLE_K st.clearTable hst

/-- `OracleNormInv` is preserved with probability 1 across `oracleLadders`. -/
theorem oracleLadders_normInv (D : Nat → Int) (MU : Nat → Nat → Int)
    (pos m : Nat) (hm : m ≤ AS18_BETA) (initNorm : Int) :
    ∀ (L pi : Nat) (st : OracleState m),
      OracleNormInv D MU pos m initNorm st →
      Pr{let stf ← oracleLadders D MU pos m hm L pi st}[OracleNormInv D MU pos m initNorm stf] = 1 := by
  classical
  have hlad_inv : ∀ (pi K : Nat) (st : OracleState m),
      OracleNormInv D MU pos m initNorm st →
      Pr{let stf ← oracleLadder D MU pi pos m hm K st}[OracleNormInv D MU pos m initNorm stf] = 1 := by
    intro pi K
    induction K with
    | zero => intro st hst; simp [oracleLadder, hst]
    | succ K ih =>
      intro st hst
      simp only [oracleLadder]
      rw [OracleComp.prEvent_bind_eq_tsum]
      have h1 : ∀ x : Fin m → Int,
          Pr{let stf ← oracleLadder D MU pi pos m hm K (oraclePush D MU pos m hm AS18_T st x)}[OracleNormInv D MU pos m initNorm stf] = 1 :=
        fun x => ih _ (oraclePush_normInv D MU pos m hm initNorm AS18_T st x hst).1
      simp_rw [h1, mul_one]
      exact OracleComp.tsum_prEvent_eq_one _
  intro L
  induction L with
  | zero => intro pi st hst; simp [oracleLadders, hst]
  | succ L ih =>
    intro pi st hst
    have hclr : OracleNormInv D MU pos m initNorm st.clearTable := hst
    simp only [oracleLadders]
    rw [OracleComp.prEvent_bind_eq_tsum]
    have hstep : ∀ st' : OracleState m,
        Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[y = st'] *
          Pr{let stf ← oracleLadders D MU pos m hm L (oracleScalePi pi) st'}[OracleNormInv D MU pos m initNorm stf] =
        if OracleNormInv D MU pos m initNorm st' then Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[y = st'] else 0 := by
      intro st'
      by_cases h : OracleNormInv D MU pos m initNorm st'
      · rw [if_pos h, ih _ st' h, mul_one]
      · rw [if_neg h]
        have hzero : Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[y = st'] = 0 := by
          have h1 := hlad_inv pi AS18_ORACLE_K st.clearTable hclr
          rw [OracleComp.prEvent_eq_tsum_ite] at h1
          have htot := OracleComp.tsum_prEvent_eq_one (oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable)
          have hsum_add : (∑' y, if OracleNormInv D MU pos m initNorm y then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0) +
              (∑' y, if ¬ OracleNormInv D MU pos m initNorm y then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0) = 1 := by
            rw [← ENNReal.tsum_add]
            exact (tsum_congr fun y => by by_cases hy : OracleNormInv D MU pos m initNorm y <;> simp [hy]).trans htot
          rw [h1] at hsum_add
          have h0 : (∑' y, if ¬ OracleNormInv D MU pos m initNorm y then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0) = 0 :=
            ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum_add)
          have hle := ENNReal.le_tsum st' (f := fun y => if ¬ OracleNormInv D MU pos m initNorm y then Pr{let z ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st.clearTable}[z = y] else 0)
          rw [if_pos h, h0] at hle
          exact le_antisymm hle bot_le
        rw [hzero, zero_mul]
    simp_rw [hstep]
    rw [← OracleComp.prEvent_eq_tsum_ite]
    exact hlad_inv pi AS18_ORACLE_K st.clearTable hclr

/-- Single-ladder AS18 hit probability bound: combines `oracleLadder_eq_drawIID_bind`,
`oraclePush_fold_equiv_iterLevelStream`, `l1_drawIID_le`, `l1_event_transfer`, and
`iid_iterLevelStream_hit_prob_ge`. -/
theorem oracleLadder_hit_prob_ge (D : Nat → Int) (MU : Nat → Nat → Int)
    (pi pos m : Nat) (hm : m ≤ AS18_BETA)
    (R : Matrix (Fin m) (Fin m) ℝ) (hdet : R.det ≠ 0)
    (s0 : ℝ) (hs0 : 0 < s0) (v : Fin m → Int) (hv_ne : v ≠ 0)
    (t : Nat) (ht : t < AS18_T) (K : Nat)
    {p_hit ε_klein : ℝ} (hp0 : 0 ≤ p_hit) (hp1 : p_hit ≤ 1) (hε : 0 ≤ ε_klein)
    (hhit : ∀ c : Fin m → Bool,
      p_hit ≤ ∑' y : { y : Fin m → Int // inCoset c y },
        (gaussRhoR R (s0 / (Real.sqrt 2) ^ t) y.1 / cosetMassR R (s0 / (Real.sqrt 2) ^ t) c) *
        ((gaussRhoR R (s0 / (Real.sqrt 2) ^ t) (y.1 + (2 : Int) • v) +
          gaussRhoR R (s0 / (Real.sqrt 2) ^ t) (y.1 - (2 : Int) • v)) /
         cosetMassR R (s0 / (Real.sqrt 2) ^ t) c))
    (hl1 : ∑' x : Fin m → Int,
        |compPmf (rv64KleinSample D MU pi pos m) x -
          gaussRhoR R s0 x / (∑' y : Fin m → Int, gaussRhoR R s0 y)| ≤ ε_klein)
    (st0 : OracleState m) (hempty : ∀ lv idx, st0.table lv idx = none)
    (B : Int) (hv_norm : as18ProjNorm MU D pos m v ≤ B)
    (hv_neg_norm : as18ProjNorm MU D pos m (-v) ≤ B) :
    ENNReal.ofReal (1 - Real.exp (-p_hit * (levelPairsLB m K t : ℝ)) - (K : ℝ) * ε_klein) ≤
      Pr{let stf ← oracleLadder D MU pi pos m hm K st0}[stf.bestNorm ≤ B] := by
  classical
  let Z_L := ∑' y : Fin m → Int, gaussRhoR R s0 y
  have hsum_g := summable_gaussRhoR hdet hs0
  have hZL_pos : 0 < Z_L :=
    lt_of_lt_of_le (gaussRhoR_pos R s0 0) (hsum_g.le_tsum 0 fun _ _ => (gaussRhoR_pos _ _ _).le)
  let q : (Fin m → Int) → ℝ := fun x => gaussRhoR R s0 x / Z_L
  have hq_nn : ∀ x, 0 ≤ q x := fun x => div_nonneg (gaussRhoR_pos _ _ _).le hZL_pos.le
  have hq_sum : Summable q := hsum_g.div_const Z_L
  have hq_one : ∑' x, q x = 1 := by
    dsimp only [q]; rw [tsum_div_const, div_self hZL_pos.ne']
  let qK : (Fin K → (Fin m → Int)) → ℝ := fun xs => ∏ i : Fin K, q (xs i)
  have hl1_K : ∑' xs : Fin K → (Fin m → Int),
      |compPmf (drawIID (rv64KleinSample D MU pi pos m) K) xs - qK xs| ≤ (K : ℝ) * ε_klein :=
    l1_drawIID_le (rv64KleinSample D MU pi pos m) q hq_nn hq_sum hq_one hε hl1 K
  have hqK_nn : ∀ xs, 0 ≤ qK xs := fun xs => Finset.prod_nonneg fun _ _ => hq_nn _
  have hqK_sum : Summable qK := by
    have hprod : ∀ n : Nat, Summable (fun xs : Fin n → (Fin m → Int) => ∏ i : Fin n, q (xs i)) := by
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
        exact (e.summable_iff).mpr (hq_sum.mul_of_nonneg ih hq_nn (fun _ => Finset.prod_nonneg fun _ _ => hq_nn _))
    exact hprod K
  let E : (Fin K → (Fin m → Int)) → Prop := fun xs =>
    ∃ d ∈ (iterLevelStream t (List.ofFn xs)).diffs, d = v ∨ d = -v
  have hideal := iid_iterLevelStream_hit_prob_ge (K := K) (t := t) hdet hs0 v hv_ne hp0 hp1 hhit
  have htrans := l1_event_transfer (drawIID (rv64KleinSample D MU pi pos m) K) qK hqK_nn hqK_sum
    hl1_K E
  have hlow : ENNReal.ofReal (1 - Real.exp (-p_hit * (levelPairsLB m K t : ℝ)) - (K : ℝ) * ε_klein) ≤
      Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[E xs] := by
    calc ENNReal.ofReal (1 - Real.exp (-p_hit * (levelPairsLB m K t : ℝ)) - (K : ℝ) * ε_klein)
        ≤ ENNReal.ofReal (Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[E xs].toReal) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[E xs] :=
          ENNReal.ofReal_toReal (prEvent_ne_top _)
  have hmono : Pr{let xs ← drawIID (rv64KleinSample D MU pi pos m) K}[E xs] ≤
      Pr{let stf ← oracleLadder D MU pi pos m hm K st0}[stf.bestNorm ≤ B] := by
    rw [oracleLadder_eq_drawIID_bind, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
    refine ENNReal.tsum_le_tsum fun xs => ?_
    by_cases hE : E xs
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
  exact le_trans hlow hmono

/-- Multi-ladder lift: if some single ladder `l < L` achieves hit probability `≥ p` from any
empty-table state, then `oracleLadders` achieves hit probability `≥ p` overall. -/
theorem oracleLadders_hit_prob_ge_of_ladder (D : Nat → Int) (MU : Nat → Nat → Int)
    (pos m : Nat) (hm : m ≤ AS18_BETA) (B : Int) (p : ENNReal) :
    ∀ (l L pi : Nat) (hl : l < L) (st0 : OracleState m),
      (∀ st : OracleState m, (∀ lv idx, st.table lv idx = none) →
        p ≤ Pr{let st' ← oracleLadder D MU (Nat.iterate oracleScalePi l pi) pos m hm AS18_ORACLE_K st}[st'.bestNorm ≤ B]) →
      p ≤ Pr{let stf ← oracleLadders D MU pos m hm L pi st0}[stf.bestNorm ≤ B] := by
  intro l
  induction l with
  | zero =>
    intro L pi hl st0 hgood
    cases L with
    | zero => omega
    | succ L' =>
      simp only [Function.iterate_zero, id_eq] at hgood
      simp only [oracleLadders]
      rw [OracleComp.prEvent_bind_eq_tsum]
      have hge : Pr{let st' ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st0.clearTable}[st'.bestNorm ≤ B] ≤
          ∑' st', Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st0.clearTable}[y = st'] *
            Pr{let stf ← oracleLadders D MU pos m hm L' (oracleScalePi pi) st'}[stf.bestNorm ≤ B] := by
        rw [OracleComp.prEvent_eq_tsum_ite]
        refine ENNReal.tsum_le_tsum fun st' => ?_
        by_cases h : st'.bestNorm ≤ B
        · rw [if_pos h, oracleLadders_preserves_bestNorm D MU pos m hm B L' (oracleScalePi pi) st' h, mul_one]
        · rw [if_neg h]; exact bot_le
      exact le_trans (hgood st0.clearTable (fun _ _ => rfl)) hge
  | succ l ih =>
    intro L pi hl st0 hgood
    cases L with
    | zero => omega
    | succ L' =>
      simp only [oracleLadders]
      rw [OracleComp.prEvent_bind_eq_tsum]
      have hgood' : ∀ st : OracleState m, (∀ lv idx, st.table lv idx = none) →
          p ≤ Pr{let st' ← oracleLadder D MU (Nat.iterate oracleScalePi l (oracleScalePi pi)) pos m hm AS18_ORACLE_K st}[st'.bestNorm ≤ B] := by
        intro st hst
        have hiter : Nat.iterate oracleScalePi l (oracleScalePi pi) = Nat.iterate oracleScalePi (l + 1) pi :=
          (Function.iterate_succ_apply oracleScalePi l pi).symm
        rw [hiter]; exact hgood st hst
      calc p = 1 * p := (one_mul p).symm
        _ = (∑' st', Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st0.clearTable}[y = st']) * p := by
            rw [OracleComp.tsum_prEvent_eq_one]
        _ = ∑' st', Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st0.clearTable}[y = st'] * p :=
            ENNReal.tsum_mul_right.symm
        _ ≤ ∑' st', Pr{let y ← oracleLadder D MU pi pos m hm AS18_ORACLE_K st0.clearTable}[y = st'] *
              Pr{let stf ← oracleLadders D MU pos m hm L' (oracleScalePi pi) st'}[stf.bestNorm ≤ B] :=
            ENNReal.tsum_le_tsum fun st' =>
              mul_le_mul_of_nonneg_left (ih L' (oracleScalePi pi) (by omega) st' hgood') zero_le

end HermiteSVP.AS18
