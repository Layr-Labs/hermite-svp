import Submission.BkzMath.EuclideanInsert
import Challenge

/-!
# Primal BKZ Convergence via Linear-Tilted Parabolic Super-Solutions

This module establishes the non-asymptotic Hermite-SVP convergence theorem for primal BKZ
(`bkzTour`, `bkzRun`) using bottom-up pairwise Euclidean insertion (`EuclideanInsert.lean`)
interleaved with exact native integer LLL (`Hex.lllNative`).

## Contents

1. **Prefix Gram-determinant monotonicity of `Hex.lllNative`**:
   - `lllNative_gramDet_le`: for any `1/4 < δ ≤ 1` (including `δ = 3/4` and `δ = 99/100`),
     running `Hex.lllNative` preserves the full determinant `gramDet b k` and never increases
     any leading prefix Gram determinant `gramDet b r` (`0 ≤ r ≤ k`).
2. **Abstract BKZ tour & run**:
   - `BlockSvpOracle`: abstract block-SVP oracle returning a nonzero block coefficient vector
     meeting the Minkowski/block-SVP bound `gammaBarRat`.
   - `bkzStep`, `bkzTourPrefix`, `bkzTour`, `bkzRun`: looping `start = 0 .. k - 2` with
     `euclideanInsert` on `[start, min (start + β) k)` followed by full `Hex.lllNative`.
   - Preservation of `memLattice`, `independent`, `gramDet _ k`, and `isLLLReduced`.
3. **Linear-tilted parabolic super-solution & zero-drift martingale**:
   - Normalized log-Gram-determinant `gTilde b i`, martingale weight `w_i = i (k - i)`,
     contraction timescale `bkzN k β = max (k^2 ⌈/⌉ (4 (β - 1))) (k - 1)`,
     slope `muBeta`, finite-block defect `dBeta`, and super-solution `gBar`.
   - Exact drift identity `w_i - (1 - 1/s_i) w_{i-1} - (1/s_i) w_{i+s_i-1} = s_i - 1 ≥ w_i / N(k, β)`.
   - Super-solution inequality `gBar i ≥ ln(γ̄_{s_i}) + (1 - 1/s_i) gBar (i - 1) + (1/s_i) gBar (i + s_i - 1)`.
   - Initial LLL defect bound `gTilde_i^(0) ≤ (ln α / 2) * w_i` (at `δ = 3/4`, `(ln 2 / 2) * w_i`).
4. **Tour contraction & `T`-tour convergence**:
   - Upward induction on `i` within each tour using non-interference + `lllNative_gramDet_le`,
     followed by induction on `t = 0 .. T`, yielding:
     `gTilde_1^(T) ≤ (k - 1) * muBeta + dBeta / k + (k - 1) * (1 - 1 / N(k, β))^T * (ln α / 2)`.
5. **All three regimes (`k = 1`, `2 ≤ k ≤ β`, `k > β ≥ 2`) → `HermiteShortVector`**:
   - Unified `bkzRun_hermiteShortVector` for any rational `gammaNum / gammaDen` dominating
     `max_{1 ≤ j ≤ n} bkzHermiteBound gammaBarRat δ j β T`.
-/

set_option autoImplicit false

namespace HermiteSVP.Bkz

open scoped BigOperators

/-! ## Section 1: Prefix Gram-Determinant Monotonicity of `Hex.lllNative` -/

/-- Every leading Gram determinant `gramDet b r` (`0 ≤ r ≤ n`) of an independent integer matrix
is strictly positive (including `r = 0`, where `gramDet b 0 = 1`). -/
private theorem gramDet_pos_of_independent {n m : Nat} (b : Hex.Matrix Int n m)
    (hind : b.independent) (r : Nat) (hr : r ≤ n) :
    0 < Hex.GramSchmidt.Int.gramDet b r hr := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [Hex.GramSchmidt.Int.gramDet_zero]
  · exact Hex.GramSchmidt.Int.gramDet_pos b hind r hr hr0

/-- Size reduction in `LLLState` leaves every leading Gram determinant unchanged. -/
private theorem sizeReduce_gramDet {n m : Nat} (s : Hex.Internal.LLLState n m)
    (hvalid : s.Valid) (k r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet (s.sizeReduce k).b r hr =
      Hex.GramSchmidt.Int.gramDet s.b r hr := by
  have hvalid' : (s.sizeReduce k).Valid := Hex.Internal.LLLState.sizeReduce_valid s k hvalid
  have hr' : r < n + 1 := Nat.lt_succ_of_le hr
  have hd : (s.sizeReduce k).d.get ⟨r, hr'⟩ = s.d.get ⟨r, hr'⟩ :=
    congrArg (fun d : _root_.Vector Nat (n + 1) => d.get ⟨r, hr'⟩)
      (Hex.Internal.LLLState.sizeReduce_d s k)
  rw [← hvalid'.d_eq r hr', hd, hvalid.d_eq r hr']

/-- Unfolding `swapStep`'s basis field on an in-bounds pivot `0 < k < n`. -/
private theorem swapStep_b_eq_adjacentSwap {n m : Nat} (s : Hex.Internal.LLLState n m)
    (k : Nat) (hk : k < n) (hk0 : 0 < k) :
    (s.swapStep k).b = Hex.GramSchmidt.Int.adjacentSwap s.b ⟨k, hk⟩ hk0 := by
  unfold Hex.Internal.LLLState.swapStep
  rw [dite_eq_left hk, dite_eq_left hk0]

/-- An adjacent swap at pivot `k` leaves every leading Gram determinant at `r ≠ k` unchanged. -/
private theorem swapStep_gramDet_of_ne {n m : Nat} (s : Hex.Internal.LLLState n m)
    (k : Nat) (hk : k < n) (hk0 : 0 < k) (r : Nat) (hr : r ≤ n) (hrk : r ≠ k) :
    Hex.GramSchmidt.Int.gramDet (s.swapStep k).b r hr =
      Hex.GramSchmidt.Int.gramDet s.b r hr := by
  rw [swapStep_b_eq_adjacentSwap s k hk hk0]
  exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne s.b ⟨k, hk⟩ hk0 r hr hrk

/-- When the integer Lovász check fails for `1/4 < δ ≤ 1`, swapping at pivot `k` strictly
decreases `gramDet _ k`. -/
private theorem swapStep_gramDet_lt_of_lovasz_fail {n m : Nat} (s : Hex.Internal.LLLState n m)
    (k : Nat) (hk : k < n) (hk0 : 0 < k) (δ : Rat) (_hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (hvalid : s.Valid) (hind : s.b.independent)
    (hfail : ¬ (Int.ofNat δ.den *
        (Int.ofNat (s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩) *
          Int.ofNat (s.d.get ⟨k - 1, Nat.lt_trans
            (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk) (Nat.lt_succ_self n)⟩) +
          ((s.ν.getRow ⟨k, hk⟩).get ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) ^ 2) ≥
        δ.num * (Int.ofNat (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2))) :
    Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) <
      Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) := by
  have hkm1lt : k - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk
  let kFin : Fin n := ⟨k, hk⟩
  let km1 : Fin n := ⟨k - 1, hkm1lt⟩
  have hkm1_succ : km1.val + 1 = kFin.val := by
    show k - 1 + 1 = k
    omega
  have hprev : Hex.GramSchmidt.prevRow kFin hk0 = km1 := Fin.ext rfl
  -- Denominator positivity and `δ.num ≤ δ.den` from `1/4 < δ ≤ 1`.
  have hden_pos_nat : 0 < δ.den := δ.den_pos
  have hden_pos_rat : (0 : Rat) < (δ.den : Rat) := by exact_mod_cast hden_pos_nat
  have hnum_le_den_rat : (δ.num : Rat) ≤ (δ.den : Rat) := by
    have heq : δ = (δ.num : Rat) / (δ.den : Rat) := (Rat.num_div_den δ).symm
    rw [heq] at hδ'
    exact (div_le_one hden_pos_rat).mp hδ'
  have hnum_le_den : δ.num ≤ Int.ofNat δ.den := by
    have h : (δ.num : Rat) ≤ ((Int.ofNat δ.den : Int) : Rat) := by
      simpa using hnum_le_den_rat
    exact_mod_cast h
  -- Rewrite stored `s.d` and `s.ν` fields to `gramDet` and `scaledCoeffs`.
  have hdk_eq : s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ =
      Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) :=
    hvalid.d_eq k (Nat.lt_succ_of_lt hk)
  have hdkPrev_eq : s.d.get ⟨k - 1, Nat.lt_trans hkm1lt (Nat.lt_succ_self n)⟩ =
      Hex.GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt hkm1lt) :=
    hvalid.d_eq (k - 1) (Nat.lt_trans hkm1lt (Nat.lt_succ_self n))
  have hdkNext_eq : s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      Hex.GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) :=
    hvalid.d_eq (k + 1) (Nat.succ_lt_succ hk)
  have hB_eq : (s.ν.getRow kFin).get km1 =
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs s.b) kFin km1 :=
    hvalid.ν_eq k (k - 1) hk hkm1lt (by omega)
  -- Strict integer inequality from the failing Lovász check and `δ.num ≤ δ.den`.
  have hfail_lt :
      Int.ofNat δ.den *
          (Int.ofNat (s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩) *
            Int.ofNat (s.d.get ⟨k - 1, Nat.lt_trans hkm1lt (Nat.lt_succ_self n)⟩) +
            ((s.ν.getRow kFin).get km1) ^ 2) <
        δ.num * (Int.ofNat (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2) :=
    Int.lt_of_not_ge hfail
  have hbound :
      δ.num * (Int.ofNat (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2) ≤
        Int.ofNat δ.den * (Int.ofNat (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2) :=
    Int.mul_le_mul_of_nonneg_right hnum_le_den (sq_nonneg _)
  have hden_pos_int : (0 : Int) < Int.ofNat δ.den := by
    rw [Int.ofNat_eq_natCast]
    exact Int.natCast_pos.mpr hden_pos_nat
  have hsq_lt :
      Int.ofNat (s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩) *
          Int.ofNat (s.d.get ⟨k - 1, Nat.lt_trans hkm1lt (Nat.lt_succ_self n)⟩) +
        ((s.ν.getRow kFin).get km1) ^ 2 <
      Int.ofNat (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) ^ 2 :=
    Int.lt_of_mul_lt_mul_left (lt_of_lt_of_le hfail_lt hbound) (le_of_lt hden_pos_int)
  rw [hdkNext_eq, hdkPrev_eq, hdk_eq, hB_eq] at hsq_lt
  -- Connect to `(s.swapStep k).b` via the exact adjacent-swap pivot product identity.
  have hprod :=
    Hex.GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product s.b km1 kFin hkm1_succ
  have hswap_eq :
      Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) =
        Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap s.b km1 kFin) k (Nat.le_of_lt hk) := by
    rw [swapStep_b_eq_adjacentSwap s k hk hk0]
    unfold Hex.GramSchmidt.Int.adjacentSwap
    rw [hprev]
  have hmul_lt :
      ((Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) : Nat) : Int) *
          ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) <
        ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) *
          ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) := by
    rw [hswap_eq]
    have hprod' :
        ((Hex.GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap s.b km1 kFin) k
            (Nat.le_of_lt hk) : Nat) : Int) *
          ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) =
        ((Hex.GramSchmidt.Int.gramDet s.b (k + 1) (Nat.succ_le_of_lt hk) : Nat) : Int) *
            ((Hex.GramSchmidt.Int.gramDet s.b km1.val (Nat.le_of_lt hkm1lt) : Nat) : Int) +
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs s.b) kFin km1) ^ 2 := hprod
    rw [hprod']
    simpa [Int.ofNat_eq_natCast, pow_two] using hsq_lt
  have hdk_pos : (0 : Int) < ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos s.b hind k (Nat.le_of_lt hk) hk0
  have hlt_int :
      ((Hex.GramSchmidt.Int.gramDet (s.swapStep k).b k (Nat.le_of_lt hk) : Nat) : Int) <
        ((Hex.GramSchmidt.Int.gramDet s.b k (Nat.le_of_lt hk) : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_right hmul_lt (le_of_lt hdk_pos)
  exact_mod_cast hlt_int

/-- Every iteration of `Hex.Internal.lllLoop` preserves the full Gram determinant and never
increases any leading prefix Gram determinant `gramDet _ r` (`0 ≤ r ≤ n`). -/
theorem lllLoop_gramDet_le_and_fullDet {n m : Nat}
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (fuel : Nat) (s : Hex.Internal.LLLState n m) (k : Nat)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hvalid : s.Valid) (hind : s.b.independent) :
    (∀ r (hr : r ≤ n),
      Hex.GramSchmidt.Int.gramDet (Hex.Internal.lllLoop s k δ hδ hδ' hk hkn fuel) r hr ≤
        Hex.GramSchmidt.Int.gramDet s.b r hr) ∧
    Hex.GramSchmidt.Int.gramDet (Hex.Internal.lllLoop s k δ hδ hδ' hk hkn fuel) n le_rfl =
      Hex.GramSchmidt.Int.gramDet s.b n le_rfl := by
  induction fuel generalizing s k hk hkn with
  | zero =>
    exact ⟨fun _ _ => le_rfl, rfl⟩
  | succ f ih =>
    simp only [Hex.Internal.lllLoop]
    by_cases hdone : k = n
    · rw [dite_eq_left hdone]
      exact ⟨fun _ _ => le_rfl, rfl⟩
    · rw [dite_eq_right hdone]
      have hlt : k < n := Nat.lt_of_le_of_ne hkn hdone
      have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
      have hsR_valid : (s.sizeReduce k).Valid :=
        Hex.Internal.LLLState.sizeReduce_valid s k hvalid
      have hsR_ind : (s.sizeReduce k).b.independent :=
        Hex.Internal.LLLState.sizeReduce_independent s k hind hvalid hsR_valid
      split_ifs with hcond
      · -- Advance branch: `sReduced` has identical Gram determinants at every prefix `r`.
        have hrec := ih (s.sizeReduce k) (k + 1) (Nat.succ_pos k)
          (Nat.succ_le_of_lt hlt) hsR_valid hsR_ind
        refine ⟨fun r hr => ?_, ?_⟩
        · exact (hrec.1 r hr).trans_eq (sizeReduce_gramDet s hvalid k r hr)
        · exact hrec.2.trans (sizeReduce_gramDet s hvalid k n le_rfl)
      · -- Swap branch: `gramDet _ k` strictly drops and every `r ≠ k` (including `r = n`) is unchanged.
        have hsS_valid : ((s.sizeReduce k).swapStep k).Valid :=
          Hex.Internal.LLLState.swapStep_valid (s.sizeReduce k) k hsR_ind hsR_valid
        have hsS_ind : ((s.sizeReduce k).swapStep k).b.independent :=
          Hex.Internal.LLLState.swapStep_independent (s.sizeReduce k) k hsR_ind hsR_valid hk0 hlt
        have hk'n : max (k - 1) 1 ≤ n :=
          Nat.max_le.2 ⟨Nat.le_trans (Nat.sub_le k 1) hkn, Nat.le_trans hk hkn⟩
        have hrec := ih ((s.sizeReduce k).swapStep k) (max (k - 1) 1)
          (Nat.le_max_right (k - 1) 1) hk'n hsS_valid hsS_ind
        refine ⟨fun r hr => ?_, ?_⟩
        · have hstep_le :
              Hex.GramSchmidt.Int.gramDet ((s.sizeReduce k).swapStep k).b r hr ≤
                Hex.GramSchmidt.Int.gramDet (s.sizeReduce k).b r hr := by
            by_cases hrk : r = k
            · subst hrk
              exact Nat.le_of_lt
                (swapStep_gramDet_lt_of_lovasz_fail (s.sizeReduce r) r hlt hk0 δ hδ hδ'
                  hsR_valid hsR_ind hcond)
            · exact (swapStep_gramDet_of_ne (s.sizeReduce k) k hlt hk0 r hr hrk).le
          exact ((hrec.1 r hr).trans hstep_le).trans_eq (sizeReduce_gramDet s hvalid k r hr)
        · have hne : n ≠ k := Nat.ne_of_gt hlt
          calc
            Hex.GramSchmidt.Int.gramDet _ n le_rfl
                = Hex.GramSchmidt.Int.gramDet ((s.sizeReduce k).swapStep k).b n le_rfl := hrec.2
            _ = Hex.GramSchmidt.Int.gramDet (s.sizeReduce k).b n le_rfl :=
                swapStep_gramDet_of_ne (s.sizeReduce k) k hlt hk0 n le_rfl hne
            _ = Hex.GramSchmidt.Int.gramDet s.b n le_rfl :=
                sizeReduce_gramDet s hvalid k n le_rfl

/-- **Prefix Gram-determinant monotonicity of `Hex.lllNative`**: for any `1/4 < δ ≤ 1`
(including `δ = 3/4` and `δ = 99/100`), `Hex.lllNative` never increases any prefix Gram
determinant `gramDet _ r` (`0 ≤ r ≤ n`). -/
theorem lllNative_gramDet_le {n m : Nat} (b : Hex.Matrix Int n m)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ n)
    (hind : b.independent) (r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet (Hex.lllNative b δ hδ hδ' hn) r hr ≤
      Hex.GramSchmidt.Int.gramDet b r hr := by
  have h := lllLoop_gramDet_le_and_fullDet δ hδ hδ'
    (Hex.Internal.lllFuel (Hex.Internal.LLLState.ofBasis b))
    (Hex.Internal.LLLState.ofBasis b) 1 (Nat.le_refl 1) hn
    (HexLLLTheory.LLLState.ofBasis_valid b) hind
  exact h.1 r hr

/-- `Hex.lllNative` preserves the full Gram determinant `gramDet _ n`. -/
theorem lllNative_fullDet {n m : Nat} (b : Hex.Matrix Int n m)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hn : 1 ≤ n)
    (hind : b.independent) :
    Hex.GramSchmidt.Int.gramDet (Hex.lllNative b δ hδ hδ' hn) n le_rfl =
      Hex.GramSchmidt.Int.gramDet b n le_rfl := by
  have h := lllLoop_gramDet_le_and_fullDet δ hδ hδ'
    (Hex.Internal.lllFuel (Hex.Internal.LLLState.ofBasis b))
    (Hex.Internal.LLLState.ofBasis b) 1 (Nat.le_refl 1) hn
    (HexLLLTheory.LLLState.ofBasis_valid b) hind
  exact h.2

/-- Specialization of `lllNative_gramDet_le` to classical `δ = 3/4`. -/
theorem lllNative_threeQuarters_gramDet_le {n m : Nat} (b : Hex.Matrix Int n m)
    (hn : 1 ≤ n) (hind : b.independent) (r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet
        (Hex.lllNative b (3 / 4) (by norm_num) (by norm_num) hn) r hr ≤
      Hex.GramSchmidt.Int.gramDet b r hr :=
  lllNative_gramDet_le b (3 / 4) (by norm_num) (by norm_num) hn hind r hr

/-- Specialization of `lllNative_gramDet_le` to strong `δ = 99/100`. -/
theorem lllNative_ninetyNineHundredths_gramDet_le {n m : Nat} (b : Hex.Matrix Int n m)
    (hn : 1 ≤ n) (hind : b.independent) (r : Nat) (hr : r ≤ n) :
    Hex.GramSchmidt.Int.gramDet
        (Hex.lllNative b (99 / 100) (by norm_num) (by norm_num) hn) r hr ≤
      Hex.GramSchmidt.Int.gramDet b r hr :=
  lllNative_gramDet_le b (99 / 100) (by norm_num) (by norm_num) hn hind r hr

/-! ## Section 2: Abstract BKZ Tour and `T`-Tour Run -/

/-- Abstract block-SVP oracle for dimension `k`, block size `β`, and squared Hermite-bound
table `gammaBarRat : Nat → Rat`. On every projected block `[start, stop)` of length
`1 ≤ stop - start ≤ β` of an independent integer basis `b`, `choose` returns a nonzero integer
coefficient vector `z` satisfying the powered Minkowski/block-SVP projected norm bound. -/
structure BlockSvpOracle (k β : Nat) (gammaBarRat : Nat → Rat) where
  choose : (b : Hex.Matrix Int k k) → (start stop : Nat) →
    (hstart : start < stop) → (hstop : stop ≤ k) → (hlen : stop - start ≤ β) →
    Fin (stop - start) → Int
  nonzero : ∀ (b : Hex.Matrix Int k k), b.independent →
    ∀ (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hlen : stop - start ≤ β),
    choose b start stop hstart hstop hlen ≠ 0
  short : ∀ (b : Hex.Matrix Int k k), b.independent →
    ∀ (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hlen : stop - start ≤ β),
    (projectedNormSq b start stop (choose b start stop hstart hstop hlen) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRat (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ)

/-- One primal BKZ step at position `start` (`start + 1 < k`): query the block-SVP oracle on
`[start, min (start + β) k)`, insert via `euclideanInsert`, and apply full `Hex.lllNative`. -/
def bkzStep {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (start : Nat) (hstart : start + 1 < k) :
    Hex.Matrix Int k k :=
  let stop := min (start + β) k
  have hstart_lt : start < stop := by omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hlen : stop - start ≤ β := by omega
  let z := oracle.choose b start stop hstart_lt hstop_le hlen
  let bIns := euclideanInsert b start stop z
  Hex.lllNative bIns δ hδ hδ' hk

/-- First `m` steps (`start = 0, 1, ..., m - 1`) of a BKZ tour. -/
def bkzTourPrefix {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) : (m : Nat) → m ≤ k - 1 → Hex.Matrix Int k k
  | 0, _ => b
  | m + 1, hm =>
      let bPrev := bkzTourPrefix oracle δ hδ hδ' hk hβ b m (by omega)
      bkzStep oracle δ hδ hδ' hk hβ bPrev m (by omega)

/-- One full primal BKZ tour looping `start = 0` to `k - 2`. -/
def bkzTour {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) : Hex.Matrix Int k k :=
  bkzTourPrefix oracle δ hδ hδ' hk hβ b (k - 1) le_rfl

/-- Primal BKZ run: initial `Hex.lllNative` followed by `T` full BKZ tours. -/
def bkzRun {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) : Nat → Hex.Matrix Int k k
  | 0 => Hex.lllNative b δ hδ hδ' hk
  | T + 1 => bkzTour oracle δ hδ hδ' hk hβ (bkzRun oracle δ hδ hδ' hk hβ b T)

theorem bkzStep_memLattice_iff {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (start : Nat) (hstart : start + 1 < k) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice (bkzStep oracle δ hδ hδ' hk hβ b start hstart) v ↔
      Hex.Matrix.memLattice b v := by
  unfold bkzStep
  rw [Hex.lllNative_memLattice_iff, euclideanInsert_memLattice_iff]

theorem bkzStep_independent {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (start : Nat) (hstart : start + 1 < k) :
    (bkzStep oracle δ hδ hδ' hk hβ b start hstart).independent := by
  unfold bkzStep
  exact Hex.lllNative_independent _ δ hδ hδ' hk
    (euclideanInsert_independent b start (min (start + β) k) _ hind)

theorem bkzStep_fullDet {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (start : Nat) (hstart : start + 1 < k) :
    Hex.GramSchmidt.Int.gramDet (bkzStep oracle δ hδ hδ' hk hβ b start hstart) k le_rfl =
      Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  unfold bkzStep
  let z := oracle.choose b start (min (start + β) k) (by omega) (Nat.min_le_right _ _) (by omega)
  have hins_ind : (euclideanInsert b start (min (start + β) k) z).independent :=
    euclideanInsert_independent b start (min (start + β) k) z hind
  rw [lllNative_fullDet _ δ hδ hδ' hk hins_ind]
  exact euclideanInsert_fullDet b start (min (start + β) k) (Nat.min_le_right _ _) z

theorem bkzStep_isLLLReduced {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (start : Nat) (hstart : start + 1 < k) :
    Hex.isLLLReduced (bkzStep oracle δ hδ hδ' hk hβ b start hstart) δ (1 / 2) := by
  unfold bkzStep
  exact Hex.lllNative_isLLLReduced _ δ hδ hδ' hk
    (euclideanInsert_independent b start (min (start + β) k) _ hind)

/-- **Non-interference of a single BKZ step**: outside `(start, min (start + β) k)`,
every prefix Gram determinant can only stay equal or decrease. -/
theorem bkzStep_gramDet_le_outside {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (start : Nat) (hstart : start + 1 < k)
    (r : Nat) (hr : r ≤ k) (hout : r ≤ start ∨ min (start + β) k ≤ r) :
    Hex.GramSchmidt.Int.gramDet (bkzStep oracle δ hδ hδ' hk hβ b start hstart) r hr ≤
      Hex.GramSchmidt.Int.gramDet b r hr := by
  unfold bkzStep
  let z := oracle.choose b start (min (start + β) k) (by omega) (Nat.min_le_right _ _) (by omega)
  have hins_ind : (euclideanInsert b start (min (start + β) k) z).independent :=
    euclideanInsert_independent b start (min (start + β) k) z hind
  have hlll := lllNative_gramDet_le _ δ hδ hδ' hk hins_ind r hr
  have heq := euclideanInsert_gramDet_eq_outside b start (min (start + β) k) z r hr hout
  exact hlll.trans_eq heq

theorem bkzTourPrefix_memLattice_iff {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (m : Nat) (hm : m ≤ k - 1) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice (bkzTourPrefix oracle δ hδ hδ' hk hβ b m hm) v ↔
      Hex.Matrix.memLattice b v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bkzTourPrefix]
    rw [bkzStep_memLattice_iff, ih (by omega)]

theorem bkzTourPrefix_independent {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (m : Nat) (hm : m ≤ k - 1) :
    (bkzTourPrefix oracle δ hδ hδ' hk hβ b m hm).independent := by
  induction m with
  | zero => exact hind
  | succ m ih =>
    simp only [bkzTourPrefix]
    exact bkzStep_independent oracle δ hδ hδ' hk hβ _ (ih (by omega)) m (by omega)

theorem bkzTourPrefix_fullDet {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (m : Nat) (hm : m ≤ k - 1) :
    Hex.GramSchmidt.Int.gramDet (bkzTourPrefix oracle δ hδ hδ' hk hβ b m hm) k le_rfl =
      Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bkzTourPrefix]
    rw [bkzStep_fullDet oracle δ hδ hδ' hk hβ _
      (bkzTourPrefix_independent oracle δ hδ hδ' hk hβ b hind m (by omega)) m (by omega),
      ih (by omega)]

theorem bkzTour_memLattice_iff {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice (bkzTour oracle δ hδ hδ' hk hβ b) v ↔
      Hex.Matrix.memLattice b v :=
  bkzTourPrefix_memLattice_iff oracle δ hδ hδ' hk hβ b (k - 1) le_rfl v

theorem bkzTour_independent {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) :
    (bkzTour oracle δ hδ hδ' hk hβ b).independent :=
  bkzTourPrefix_independent oracle δ hδ hδ' hk hβ b hind (k - 1) le_rfl

theorem bkzTour_fullDet {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) :
    Hex.GramSchmidt.Int.gramDet (bkzTour oracle δ hδ hδ' hk hβ b) k le_rfl =
      Hex.GramSchmidt.Int.gramDet b k le_rfl :=
  bkzTourPrefix_fullDet oracle δ hδ hδ' hk hβ b hind (k - 1) le_rfl

theorem bkzRun_memLattice_iff {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (T : Nat) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice (bkzRun oracle δ hδ hδ' hk hβ b T) v ↔
      Hex.Matrix.memLattice b v := by
  induction T with
  | zero => exact Hex.lllNative_memLattice_iff b δ hδ hδ' hk v
  | succ T ih =>
    simp only [bkzRun]
    rw [bkzTour_memLattice_iff, ih]

theorem bkzRun_independent {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (T : Nat) :
    (bkzRun oracle δ hδ hδ' hk hβ b T).independent := by
  induction T with
  | zero => exact Hex.lllNative_independent b δ hδ hδ' hk hind
  | succ T ih =>
    simp only [bkzRun]
    exact bkzTour_independent oracle δ hδ hδ' hk hβ _ ih

theorem bkzRun_fullDet {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (T : Nat) :
    Hex.GramSchmidt.Int.gramDet (bkzRun oracle δ hδ hδ' hk hβ b T) k le_rfl =
      Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction T with
  | zero => exact lllNative_fullDet b δ hδ hδ' hk hind
  | succ T ih =>
    simp only [bkzRun]
    rw [bkzTour_fullDet oracle δ hδ hδ' hk hβ _
      (bkzRun_independent oracle δ hδ hδ' hk hβ b hind T), ih]

theorem bkzRun_isLLLReduced {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent) (T : Nat) :
    Hex.isLLLReduced (bkzRun oracle δ hδ hδ' hk hβ b T) δ (1 / 2) := by
  induction T with
  | zero => exact Hex.lllNative_isLLLReduced b δ hδ hδ' hk hind
  | succ T ih =>
    simp only [bkzRun, bkzTour]
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · -- `k = 1`: `bkzTour` performs 0 steps and returns the already reduced basis.
      simpa [bkzTourPrefix] using ih
    · -- `k ≥ 2`: `k - 1 = (k - 2) + 1`, so the last step is `bkzStep` which ends in `lllNative`.
      have hsub : k - 1 = (k - 2) + 1 := by omega
      have hEq :
          bkzTourPrefix oracle δ hδ hδ' hk hβ (bkzRun oracle δ hδ hδ' hk hβ b T) (k - 1) le_rfl =
            bkzTourPrefix oracle δ hδ hδ' hk hβ (bkzRun oracle δ hδ hδ' hk hβ b T)
              ((k - 2) + 1) (by omega) := by
        congr 1
      rw [hEq]
      simp only [bkzTourPrefix]
      exact bkzStep_isLLLReduced oracle δ hδ hδ' hk hβ _
        (bkzTourPrefix_independent oracle δ hδ hδ' hk hβ _
          (bkzRun_independent oracle δ hδ hδ' hk hβ b hind T) (k - 2) (by omega))
        (k - 2) (by omega)

/-! ## Section 3: Linear-Tilted Parabolic Super-Solution & Zero-Drift Martingale -/

/-- Normalized log-Gram-determinant `g̃_i(b) = ln(d_i) - (i / k) * ln(d_k)`. -/
noncomputable def gTilde {k : Nat} (b : Hex.Matrix Int k k) (i : Nat) (hi : i ≤ k) : ℝ :=
  Real.log (Hex.GramSchmidt.Int.gramDet b i hi : ℝ) -
    ((i : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)

theorem gTilde_zero {k : Nat} (b : Hex.Matrix Int k k) :
    gTilde b 0 (Nat.zero_le k) = 0 := by
  unfold gTilde
  simp [Hex.GramSchmidt.Int.gramDet_zero]

theorem gTilde_full {k : Nat} (b : Hex.Matrix Int k k) (hk : 1 ≤ k) :
    gTilde b k le_rfl = 0 := by
  unfold gTilde
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [div_self hkR]

theorem gTilde_mono {k : Nat} {b1 b2 : Hex.Matrix Int k k}
    (hind1 : b1.independent)
    (hfull : Hex.GramSchmidt.Int.gramDet b1 k le_rfl =
      Hex.GramSchmidt.Int.gramDet b2 k le_rfl)
    {i : Nat} (hi : i ≤ k)
    (hle : Hex.GramSchmidt.Int.gramDet b1 i hi ≤ Hex.GramSchmidt.Int.gramDet b2 i hi) :
    gTilde b1 i hi ≤ gTilde b2 i hi := by
  unfold gTilde
  rw [hfull]
  have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b1 i hi : ℝ) := by
    exact_mod_cast gramDet_pos_of_independent b1 hind1 i hi
  have hlog : Real.log (Hex.GramSchmidt.Int.gramDet b1 i hi : ℝ) ≤
      Real.log (Hex.GramSchmidt.Int.gramDet b2 i hi : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast hle)
  linarith

/-- Parabolic martingale weight `w_i = i (k - i)`. -/
def martingaleWeight (k i : Nat) : ℝ :=
  (i : ℝ) * ((k - i : Nat) : ℝ)

theorem martingaleWeight_nonneg (k i : Nat) : 0 ≤ martingaleWeight k i := by
  unfold martingaleWeight
  positivity

theorem martingaleWeight_zero (k : Nat) : martingaleWeight k 0 = 0 := by
  simp [martingaleWeight]

theorem martingaleWeight_full (k : Nat) : martingaleWeight k k = 0 := by
  simp [martingaleWeight]

theorem martingaleWeight_one {k : Nat} (hk : 1 ≤ k) :
    martingaleWeight k 1 = (k : ℝ) - 1 := by
  unfold martingaleWeight
  rw [Nat.cast_sub hk]
  ring

/-- Block length `s_i = min (i - 1 + β) k - (i - 1)` for the tour step updating index `i`
(`start = i - 1`, `stop = i - 1 + s_i = min (i - 1 + β) k`). -/
def blockLen (k β i : Nat) : Nat :=
  min (i - 1 + β) k - (i - 1)

/-- Contraction timescale `N(k, β) = max (⌈k² / (4 (β - 1))⌉) (k - 1)`. -/
def bkzN (k β : Nat) : Nat :=
  max ((k * k) ⌈/⌉ (4 * (β - 1))) (k - 1)

theorem bkzN_pos {k β : Nat} (hk : 2 ≤ k) : 0 < bkzN k β := by
  unfold bkzN
  have h1 : 1 ≤ k - 1 := by omega
  exact lt_of_lt_of_le (by omega) (le_max_right _ _)

theorem one_le_bkzN {k β : Nat} (hk : 2 ≤ k) : (1 : ℝ) ≤ (bkzN k β : ℝ) := by
  exact_mod_cast bkzN_pos (β := β) hk

theorem contractionFactor_nonneg {k β : Nat} (hk : 2 ≤ k) :
    0 ≤ 1 - 1 / (bkzN k β : ℝ) := by
  have h1 : (1 : ℝ) ≤ (bkzN k β : ℝ) := one_le_bkzN hk
  have hpos : (0 : ℝ) < (bkzN k β : ℝ) := lt_of_lt_of_le one_pos h1
  have hdiv : 1 / (bkzN k β : ℝ) ≤ 1 := (div_le_one hpos).mpr h1
  linarith

theorem contractionFactor_le_one {k β : Nat} (hk : 2 ≤ k) :
    1 - 1 / (bkzN k β : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk
  have hdiv : 0 ≤ 1 / (bkzN k β : ℝ) := by positivity
  linarith

/-- **Exact parabolic martingale drift identity**:
`w_i - (1 - 1 / s_i) * w_{i-1} - (1 / s_i) * w_{i + s_i - 1} = s_i - 1`. -/
theorem martingaleWeight_drift {k β i : Nat} (hβ : 2 ≤ β) (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    martingaleWeight k i -
      (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) -
      (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) = (s : ℝ) - 1 := by
  intro s
  have hs2 : 2 ≤ s := by
    dsimp only [s, blockLen]
    omega
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstop_le : i - 1 + s ≤ k := by
    dsimp only [s, blockLen]
    omega
  have hi_le : i ≤ k := Nat.le_of_lt hik
  have him1_le : i - 1 ≤ k := by omega
  unfold martingaleWeight
  rw [Nat.cast_sub hi_le, Nat.cast_sub him1_le, Nat.cast_sub hstop_le,
    Nat.cast_add, Nat.cast_sub hi1]
  push_cast
  field_simp [hs_ne]
  ring

/-- **Timescale dominance**: `s_i - 1 ≥ w_i / N(k, β)` for every `1 ≤ i ≤ k - 1` and `2 ≤ β`. -/
theorem martingaleWeight_drift_ge {k β i : Nat} (hβ : 2 ≤ β) (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    martingaleWeight k i / (bkzN k β : ℝ) ≤ (s : ℝ) - 1 := by
  intro s
  have hk2 : 2 ≤ k := by omega
  have hN_pos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk2
  rw [div_le_iff₀ hN_pos]
  have hi_le : i ≤ k := Nat.le_of_lt hik
  unfold martingaleWeight
  by_cases hfull : i - 1 + β ≤ k
  · -- Interior block: `s = β`, and `4 * i * (k - i) ≤ k^2 ≤ 4 * (β - 1) * N(k, β)`.
    have hs_eq : s = β := by
      dsimp only [s, blockLen]
      omega
    rw [hs_eq]
    have h4pos : 0 < 4 * (β - 1) := by omega
    have hceil : k * k ≤ (4 * (β - 1)) * ((k * k) ⌈/⌉ (4 * (β - 1))) :=
      (ceilDiv_le_iff_le_mul h4pos).mp le_rfl
    have hN_ge : (k * k) ⌈/⌉ (4 * (β - 1)) ≤ bkzN k β := le_max_left _ _
    have hk2_le_nat : k * k ≤ (4 * (β - 1)) * bkzN k β :=
      hceil.trans (Nat.mul_le_mul_left _ hN_ge)
    have hk2_le : (k : ℝ) * (k : ℝ) ≤ 4 * (((β : ℝ) - 1) * (bkzN k β : ℝ)) := by
      have hcast : ((k * k : Nat) : ℝ) ≤ (((4 * (β - 1)) * bkzN k β : Nat) : ℝ) := by
        exact_mod_cast hk2_le_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ β)] at hcast
      push_cast at hcast
      have hassoc : (4 : ℝ) * ((β : ℝ) - 1) * (bkzN k β : ℝ) =
          4 * (((β : ℝ) - 1) * (bkzN k β : ℝ)) := by ring
      linarith
    have hquad : 4 * ((i : ℝ) * ((k - i : Nat) : ℝ)) ≤ (k : ℝ) * (k : ℝ) := by
      rw [Nat.cast_sub hi_le]
      nlinarith [sq_nonneg ((k : ℝ) - 2 * (i : ℝ))]
    linarith
  · -- Tail block hitting `k`: `s = k - (i - 1)`, so `s - 1 = k - i` and `i ≤ k - 1 ≤ N(k, β)`.
    have hs_eq : s - 1 = k - i := by
      dsimp only [s, blockLen]
      omega
    have hs1 : 1 ≤ s := by
      dsimp only [s, blockLen]
      omega
    have hs_real : (s : ℝ) - 1 = ((k - i : Nat) : ℝ) := by
      rw [← hs_eq, Nat.cast_sub hs1]
      simp
    rw [hs_real]
    have hi_le_N : (i : ℝ) ≤ (bkzN k β : ℝ) := by
      have hnat : i ≤ bkzN k β := le_trans (by omega : i ≤ k - 1) (le_max_right _ _)
      exact_mod_cast hnat
    have hki_nn : (0 : ℝ) ≤ ((k - i : Nat) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hi_le_N hki_nn
    simpa [mul_comm] using hmul

/-- One-step martingale weight contraction:
`(1 - 1 / s_i) * w_{i-1} + (1 / s_i) * w_{i + s_i - 1} ≤ (1 - 1 / N(k, β)) * w_i`. -/
theorem martingaleWeight_step_le {k β i : Nat} (hβ : 2 ≤ β) (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) +
      (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) ≤
      (1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k i := by
  intro s
  have hdrift := martingaleWeight_drift hβ hi1 hik
  have hge := martingaleWeight_drift_ge hβ hi1 hik
  have hdiv : (1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k i =
      martingaleWeight k i - martingaleWeight k i / (bkzN k β : ℝ) := by ring
  linarith

/-- Asymptotic per-index log-slope `μ_β = ln(gammaBarRat β) / (β - 1)`. -/
noncomputable def muBeta (gammaBarRat : Nat → Rat) (β : Nat) : ℝ :=
  Real.log (gammaBarRat β : ℝ) / ((β - 1 : Nat) : ℝ)

theorem muBeta_nonneg {gammaBarRat : Nat → Rat} {β : Nat}
    (_hβ : 2 ≤ β) (hgb : (1 : ℝ) ≤ (gammaBarRat β : ℝ)) :
    0 ≤ muBeta gammaBarRat β := by
  unfold muBeta
  have hlog : 0 ≤ Real.log (gammaBarRat β : ℝ) := Real.log_nonneg hgb
  have hden : (0 : ℝ) ≤ ((β - 1 : Nat) : ℝ) := Nat.cast_nonneg _
  exact div_nonneg hlog hden

/-- Single-size excess defect `max 0 (s * (ln(gammaBarRat s) - (s - 1) * μ_β))`. -/
noncomputable def blockDefect (gammaBarRat : Nat → Rat) (β s : Nat) : ℝ :=
  max 0 ((s : ℝ) * (Real.log (gammaBarRat s : ℝ) -
    ((s - 1 : Nat) : ℝ) * muBeta gammaBarRat β))

/-- Running maximum of `blockDefect` over `2 ≤ s ≤ m`. -/
noncomputable def dBetaAux (gammaBarRat : Nat → Rat) (β : Nat) : Nat → ℝ
  | 0 => 0
  | 1 => 0
  | s + 2 => max (dBetaAux gammaBarRat β (s + 1)) (blockDefect gammaBarRat β (s + 2))

/-- Finite-block tail defect `D_β = max_{2 ≤ s ≤ β} max(0, s (ln(gammaBarRat s) - (s - 1) μ_β))`. -/
noncomputable def dBeta (gammaBarRat : Nat → Rat) (β : Nat) : ℝ :=
  dBetaAux gammaBarRat β β

theorem dBetaAux_nonneg (gammaBarRat : Nat → Rat) (β m : Nat) :
    0 ≤ dBetaAux gammaBarRat β m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact le_rfl
    | succ m' =>
      simp only [dBetaAux]
      exact le_max_of_le_left ih

theorem dBeta_nonneg (gammaBarRat : Nat → Rat) (β : Nat) :
    0 ≤ dBeta gammaBarRat β :=
  dBetaAux_nonneg gammaBarRat β β

private theorem blockDefect_le_dBetaAux (gammaBarRat : Nat → Rat) (β : Nat) :
    ∀ {m s : Nat}, 2 ≤ s → s ≤ m → blockDefect gammaBarRat β s ≤ dBetaAux gammaBarRat β m := by
  intro m
  induction m with
  | zero => intro s hs hsm; omega
  | succ m ih =>
    cases m with
    | zero => intro s hs hsm; omega
    | succ m' =>
      intro s hs hsm
      simp only [dBetaAux]
      rcases Nat.eq_or_lt_of_le hsm with rfl | hlt
      · exact le_max_right _ _
      · exact le_max_of_le_left (ih hs (by omega))

theorem blockDefect_le_dBeta (gammaBarRat : Nat → Rat) {β s : Nat}
    (hs2 : 2 ≤ s) (hsβ : s ≤ β) :
    blockDefect gammaBarRat β s ≤ dBeta gammaBarRat β :=
  blockDefect_le_dBetaAux gammaBarRat β hs2 hsβ

/-- Linear-tilted parabolic super-solution:
`ḡ_i = μ_β * i (k - i) + (i / k) * D_β` for `0 ≤ i < k`, and `ḡ_k = 0`. -/
noncomputable def gBar (gammaBarRat : Nat → Rat) (k β i : Nat) : ℝ :=
  if i < k then
    muBeta gammaBarRat β * martingaleWeight k i +
      ((i : ℝ) / (k : ℝ)) * dBeta gammaBarRat β
  else
    0

theorem gBar_zero (gammaBarRat : Nat → Rat) (k β : Nat) :
    gBar gammaBarRat k β 0 = 0 := by
  unfold gBar
  split_ifs
  · simp [martingaleWeight]
  · rfl

theorem gBar_full (gammaBarRat : Nat → Rat) (k β : Nat) :
    gBar gammaBarRat k β k = 0 := by
  unfold gBar
  simp

theorem gBar_nonneg {gammaBarRat : Nat → Rat} {k β : Nat}
    (hβ : 2 ≤ β) (hgb : (1 : ℝ) ≤ (gammaBarRat β : ℝ)) (i : Nat) :
    0 ≤ gBar gammaBarRat k β i := by
  unfold gBar
  split_ifs
  · have hmu := muBeta_nonneg hβ hgb
    have hw := martingaleWeight_nonneg k i
    have hd := dBeta_nonneg gammaBarRat β
    have hfrac : (0 : ℝ) ≤ (i : ℝ) / (k : ℝ) := by positivity
    exact add_nonneg (mul_nonneg hmu hw) (mul_nonneg hfrac hd)
  · exact le_rfl

/-- **Super-solution inequality**: for every `1 ≤ i ≤ k - 1` and `2 ≤ β`,
`ln(gammaBarRat s_i) + (1 - 1/s_i) ḡ_{i-1} + (1/s_i) ḡ_{i + s_i - 1} ≤ ḡ_i`. -/
theorem gBar_supersolution (gammaBarRat : Nat → Rat) {k β i : Nat}
    (hβ : 2 ≤ β) (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    Real.log (gammaBarRat s : ℝ) +
      (1 - 1 / (s : ℝ)) * gBar gammaBarRat k β (i - 1) +
      (1 / (s : ℝ)) * gBar gammaBarRat k β (i - 1 + s) ≤
      gBar gammaBarRat k β i := by
  intro s
  have hs2 : 2 ≤ s := by
    dsimp only [s, blockLen]
    omega
  have hsβ : s ≤ β := by
    dsimp only [s, blockLen]
    omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have him1_lt : i - 1 < k := by omega
  have hdrift := martingaleWeight_drift hβ hi1 hik
  have hw_comb :
      (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) +
        (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) =
      martingaleWeight k i - ((s : ℝ) - 1) := by
    linarith
  by_cases hlt : i - 1 + β < k
  · -- Strictly interior block: `s = β` and `i - 1 + s < k`, so all three points use the `< k` branch.
    have hs_eq : s = β := by
      dsimp only [s, blockLen]
      omega
    have hstop_lt : i - 1 + s < k := by omega
    simp only [gBar, ite_eq_left hik, ite_eq_left him1_lt, ite_eq_left hstop_lt]
    have hmu_mul : ((β : ℝ) - 1) * muBeta gammaBarRat β = Real.log (gammaBarRat β : ℝ) := by
      unfold muBeta
      have hβ1 : ((β - 1 : Nat) : ℝ) = (β : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ β)]; simp
      have hβ1_ne : (β : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
        linarith
      rw [hβ1]
      field_simp [hβ1_ne]
    have hlin :
        (1 - 1 / (s : ℝ)) * (((i - 1 : Nat) : ℝ) / (k : ℝ)) +
          (1 / (s : ℝ)) * (((i - 1 + s : Nat) : ℝ) / (k : ℝ)) =
        (i : ℝ) / (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hi1]
      push_cast
      field_simp [hs_ne, hk_ne]
      ring
    have hlhs :
        Real.log (gammaBarRat s : ℝ) +
          (1 - 1 / (s : ℝ)) *
            (muBeta gammaBarRat β * martingaleWeight k (i - 1) +
              ((i - 1 : Nat) : ℝ) / (k : ℝ) * dBeta gammaBarRat β) +
          (1 / (s : ℝ)) *
            (muBeta gammaBarRat β * martingaleWeight k (i - 1 + s) +
              ((i - 1 + s : Nat) : ℝ) / (k : ℝ) * dBeta gammaBarRat β) =
        Real.log (gammaBarRat s : ℝ) +
          muBeta gammaBarRat β *
            ((1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) +
              (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s)) +
          ((1 - 1 / (s : ℝ)) * (((i - 1 : Nat) : ℝ) / (k : ℝ)) +
            (1 / (s : ℝ)) * (((i - 1 + s : Nat) : ℝ) / (k : ℝ))) * dBeta gammaBarRat β := by
      ring
    rw [hlhs, hw_comb, hlin, hs_eq, mul_sub, mul_comm (muBeta gammaBarRat β) ((β : ℝ) - 1),
      hmu_mul]
    linarith
  · -- Tail block: `i - 1 + s = k`, so `gBar (i - 1 + s) = 0` and the boundary jump supplies `D_β / s`.
    have hstop_eq : i - 1 + s = k := by
      dsimp only [s, blockLen]
      omega
    have hstop_not_lt : ¬ (i - 1 + s < k) := by omega
    simp only [gBar, ite_eq_left hik, ite_eq_left him1_lt, ite_eq_right hstop_not_lt,
      mul_zero, add_zero]
    have hw_tail : (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) =
        martingaleWeight k i - ((s : ℝ) - 1) := by
      have hwk : martingaleWeight k (i - 1 + s) = 0 := by
        rw [hstop_eq, martingaleWeight_full]
      rw [hwk, mul_zero, add_zero] at hw_comb
      exact hw_comb
    have hlin_jump :
        (i : ℝ) / (k : ℝ) - (1 - 1 / (s : ℝ)) * (((i - 1 : Nat) : ℝ) / (k : ℝ)) =
          1 / (s : ℝ) := by
      have hk_eq : (k : ℝ) = (i : ℝ) - 1 + (s : ℝ) := by
        have h := congrArg (fun m : Nat => (m : ℝ)) hstop_eq.symm
        rw [Nat.cast_add, Nat.cast_sub hi1] at h
        simpa using h
      rw [Nat.cast_sub hi1]
      push_cast
      field_simp [hs_ne, hk_ne]
      rw [hk_eq]
      ring
    have hdef : (s : ℝ) * (Real.log (gammaBarRat s : ℝ) -
        ((s - 1 : Nat) : ℝ) * muBeta gammaBarRat β) ≤ dBeta gammaBarRat β :=
      (le_max_right _ _).trans (blockDefect_le_dBeta gammaBarRat hs2 hsβ)
    have hdef_div :
        Real.log (gammaBarRat s : ℝ) - ((s : ℝ) - 1) * muBeta gammaBarRat β ≤
          (1 / (s : ℝ)) * dBeta gammaBarRat β := by
      have hs1_cast : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
      rw [hs1_cast] at hdef
      have h := (le_div_iff₀' hs_pos).mpr hdef
      simpa [div_eq_mul_inv, mul_comm] using h
    have hdiff :
        (muBeta gammaBarRat β * martingaleWeight k i + (i : ℝ) / (k : ℝ) * dBeta gammaBarRat β) -
          (Real.log (gammaBarRat s : ℝ) +
            (1 - 1 / (s : ℝ)) *
              (muBeta gammaBarRat β * martingaleWeight k (i - 1) +
                ((i - 1 : Nat) : ℝ) / (k : ℝ) * dBeta gammaBarRat β)) =
        (1 / (s : ℝ)) * dBeta gammaBarRat β -
          (Real.log (gammaBarRat s : ℝ) - ((s : ℝ) - 1) * muBeta gammaBarRat β) := by
      have hmul_w :
          (1 - 1 / (s : ℝ)) * (muBeta gammaBarRat β * martingaleWeight k (i - 1)) =
            muBeta gammaBarRat β * ((1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1)) := by ring
      calc
        _ = muBeta gammaBarRat β *
              (martingaleWeight k i - (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1)) +
            ((i : ℝ) / (k : ℝ) - (1 - 1 / (s : ℝ)) * (((i - 1 : Nat) : ℝ) / (k : ℝ))) *
              dBeta gammaBarRat β -
            Real.log (gammaBarRat s : ℝ) := by ring
        _ = muBeta gammaBarRat β * ((s : ℝ) - 1) +
            (1 / (s : ℝ)) * dBeta gammaBarRat β - Real.log (gammaBarRat s : ℝ) := by
              rw [hw_tail, hlin_jump]; ring
        _ = _ := by ring
    linarith

/-! ### Initial LLL Defect Bound -/

/-- LLL log-slope `ln(1 / (δ - 1/4)) / 2`, which equals `ln 2 / 2` at `δ = 3/4`. -/
noncomputable def lllLogSlope (δ : Rat) : ℝ :=
  Real.log (1 / ((δ : ℝ) - 1 / 4)) / 2

theorem lllLogSlope_threeQuarters : lllLogSlope (3 / 4) = Real.log 2 / 2 := by
  unfold lllLogSlope
  norm_num

theorem lllLogSlope_nonneg {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    0 ≤ lllLogSlope δ := by
  unfold lllLogSlope
  have hδR : (1 / 4 : ℝ) < (δ : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hδ
  have hδR' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ'
  have hden_pos : (0 : ℝ) < (δ : ℝ) - 1 / 4 := by linarith
  have hden_le : (δ : ℝ) - 1 / 4 ≤ 1 := by linarith
  have hge1 : (1 : ℝ) ≤ 1 / ((δ : ℝ) - 1 / 4) := (one_le_div hden_pos).mpr hden_le
  have hlog : 0 ≤ Real.log (1 / ((δ : ℝ) - 1 / 4)) := Real.log_nonneg hge1
  linarith

/-- Splitting `∑ j : Fin k, f j` at an index `i ≤ k`. -/
private theorem sum_split_fin {k : Nat} (i : Nat) (hi : i ≤ k) (f : Fin k → ℝ) :
    (∑ j : Fin k, f j) =
      (∑ a : Fin i, f ⟨a.val, by omega⟩) +
      (∑ b : Fin (k - i), f ⟨i + b.val, by omega⟩) := by
  induction k with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp
    · have hik : i ≤ k := Nat.le_of_lt_succ hlt
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [Fin.sum_univ_castSucc, ih hik (fun j => f j.castSucc)]
      have htail :
          (∑ b : Fin (k + 1 - i), f ⟨i + b.val, by omega⟩) =
            (∑ b : Fin (k - i), f ⟨i + b.val, by omega⟩) + f (Fin.last k) := by
        let g : Fin ((k - i) + 1) → ℝ := fun b => f ⟨i + b.val, by omega⟩
        have hcast :
            (∑ b : Fin (k + 1 - i), f ⟨i + b.val, by omega⟩) =
              ∑ b : Fin ((k - i) + 1), g b := by
          refine Fintype.sum_equiv (finCongr hsub) _ _ fun b => ?_
          rfl
        rw [hcast, Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) rfl ?_
        dsimp only [g]
        congr 1
        apply Fin.ext
        show i + (k - i) = k
        omega
      rw [htail, add_assoc]
      rfl

/-- Arithmetic progression sum `2 * ∑ a : Fin m, (a.val : ℝ) = m * (m - 1)`. -/
private theorem two_mul_sum_fin (m : Nat) :
    2 * (∑ a : Fin m, (a.val : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Exact closed form for the double index-gap sum across a prefix/suffix cut at `i ≤ k`. -/
private theorem double_sum_gap {k i : Nat} (hi : i ≤ k) :
    (∑ a : Fin i, ∑ b : Fin (k - i), (((i + b.val) - a.val : Nat) : ℝ)) =
      (k : ℝ) * martingaleWeight k i / 2 := by
  have hrew :
      (∑ a : Fin i, ∑ b : Fin (k - i), (((i + b.val) - a.val : Nat) : ℝ)) =
        ∑ a : Fin i, ∑ b : Fin (k - i), ((i : ℝ) + (b.val : ℝ) - (a.val : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hle : a.val ≤ i + b.val := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
  rw [hrew]
  have hinner : ∀ a : Fin i,
      (∑ b : Fin (k - i), ((i : ℝ) + (b.val : ℝ) - (a.val : ℝ))) =
        ((k - i : Nat) : ℝ) * ((i : ℝ) - (a.val : ℝ)) +
          ∑ b : Fin (k - i), (b.val : ℝ) := by
    intro a
    have hsplit :
        (∑ b : Fin (k - i), ((i : ℝ) + (b.val : ℝ) - (a.val : ℝ))) =
          (∑ _b : Fin (k - i), ((i : ℝ) - (a.val : ℝ))) +
            ∑ b : Fin (k - i), (b.val : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfirst :
      (∑ a : Fin i, ((k - i : Nat) : ℝ) * ((i : ℝ) - (a.val : ℝ))) =
        ((k - i : Nat) : ℝ) * ((i : ℝ) * (i : ℝ) - ∑ a : Fin i, (a.val : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hfirst]
  have hsum_i := two_mul_sum_fin i
  have hsum_ki := two_mul_sum_fin (k - i)
  have hki_cast : ((k - i : Nat) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hi
  have hSi : (∑ a : Fin i, (a.val : ℝ)) = (i : ℝ) * ((i : ℝ) - 1) / 2 := by linarith
  have hSki : (∑ b : Fin (k - i), (b.val : ℝ)) =
      ((k : ℝ) - (i : ℝ)) * (((k : ℝ) - (i : ℝ)) - 1) / 2 := by
    rw [hki_cast] at hsum_ki
    linarith
  unfold martingaleWeight
  rw [hki_cast, hSi, hSki]
  ring

/-- Logarithmic telescoping of leading Gram determinants into Gram-Schmidt squared norms. -/
private theorem log_gramDet_eq_sum {k : Nat} (b : Hex.Matrix Int k k) (hind : b.independent)
    (i : Nat) (hi : i ≤ k) :
    Real.log (Hex.GramSchmidt.Int.gramDet b i hi : ℝ) =
      ∑ a : Fin i,
        Real.log ((((Hex.GramSchmidt.Int.basis b).row ⟨a.val, by omega⟩).normSq : Rat) : ℝ) := by
  induction i with
  | zero =>
    simp [Hex.GramSchmidt.Int.gramDet_zero]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]
    have hhi : i ≤ k := Nat.le_of_lt hi
    have hstep := Hex.GramSchmidt.Int.basis_normSq b hind i hi
    have hdi_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b i hhi : ℝ) := by
      exact_mod_cast gramDet_pos_of_independent b hind i hhi
    have hdi1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (i + 1) hi : ℝ) := by
      exact_mod_cast gramDet_pos_of_independent b hind (i + 1) hi
    have hstep_real :
        ((((Hex.GramSchmidt.Int.basis b).row ⟨i, hi⟩).normSq : Rat) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b (i + 1) hi : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b i hhi : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hstep
      simpa using hcast
    have hnorm_pos :
        (0 : ℝ) < ((((Hex.GramSchmidt.Int.basis b).row ⟨i, hi⟩).normSq : Rat) : ℝ) := by
      rw [hstep_real]
      exact div_pos hdi1_pos hdi_pos
    have hmul_eq :
        (Hex.GramSchmidt.Int.gramDet b (i + 1) hi : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b i hhi : ℝ) *
            ((((Hex.GramSchmidt.Int.basis b).row ⟨i, hi⟩).normSq : Rat) : ℝ) := by
      rw [hstep_real]
      field_simp [ne_of_gt hdi_pos]
    rw [hmul_eq, Real.log_mul (ne_of_gt hdi_pos) (ne_of_gt hnorm_pos), ih hhi]
    rfl

/-- **Initial LLL defect bound** for any `(δ, 1/2)`-LLL-reduced independent basis (`1/4 < δ ≤ 1`):
`g̃_i(b) ≤ (ln(1 / (δ - 1/4)) / 2) * w_i` for every `0 ≤ i ≤ k`. -/
theorem initial_lll_defect_bound {k : Nat} (b : Hex.Matrix Int k k) (hk : 1 ≤ k)
    (hind : b.independent) {δ : Rat} (hδ : 1 / 4 < δ) (_hδ' : δ ≤ 1)
    (hred : Hex.isLLLReduced b δ (1 / 2)) (i : Nat) (hi : i ≤ k) :
    gTilde b i hi ≤ lllLogSlope δ * martingaleWeight k i := by
  let f : Fin k → ℝ := fun j =>
    Real.log ((((Hex.GramSchmidt.Int.basis b).row j).normSq : Rat) : ℝ)
  have hα_pos : (0 : ℝ) < 1 / ((δ : ℝ) - 1 / 4) := by
    have hδR : (1 / 4 : ℝ) < (δ : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hδ
    positivity
  have hδη : (1 / 2 : Rat) * (1 / 2) < δ := by linarith
  -- Pairwise log-norm comparison via `Hex.Internal.LLLCore.teleBoundAdd`.
  have hpair : ∀ (a : Fin i) (c : Fin (k - i)),
      f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩ ≤
        (((i + c.val) - a.val : Nat) : ℝ) * Real.log (1 / ((δ : ℝ) - 1 / 4)) := by
    intro a c
    have hdiff_eq : a.val + ((i + c.val) - a.val) = i + c.val := by omega
    have htele := Hex.Internal.LLLCore.teleBoundAdd b hred hδη a.val ((i + c.val) - a.val)
      (by omega)
    have hfin1 : (⟨a.val, Nat.lt_of_le_of_lt (Nat.le_add_right a.val ((i + c.val) - a.val))
        (by omega)⟩ : Fin k) = ⟨a.val, by omega⟩ := Fin.ext rfl
    have hfin2 : (⟨a.val + ((i + c.val) - a.val), by omega⟩ : Fin k) =
        ⟨i + c.val, by omega⟩ := Fin.ext hdiff_eq
    rw [hfin1, hfin2] at htele
    have htele_real :
        ((((Hex.GramSchmidt.Int.basis b).row ⟨a.val, by omega⟩).normSq : Rat) : ℝ) ≤
          (1 / ((δ : ℝ) - 1 / 4)) ^ ((i + c.val) - a.val) *
            ((((Hex.GramSchmidt.Int.basis b).row ⟨i + c.val, by omega⟩).normSq : Rat) : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr htele
      have h24 : (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ := by norm_num
      simpa [Hex.Internal.LLLCore.basisNormSq, h24] using hcast
    have hpos_a :
        (0 : ℝ) < ((((Hex.GramSchmidt.Int.basis b).row ⟨a.val, by omega⟩).normSq : Rat) : ℝ) := by
      have hbn := Hex.GramSchmidt.Int.basis_normSq b hind a.val (by omega)
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hbn
      have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (a.val + 1) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_of_independent b hind (a.val + 1) (by omega)
      have h0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b a.val (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_of_independent b hind a.val (by omega)
      rw [show ((((Hex.GramSchmidt.Int.basis b).row ⟨a.val, by omega⟩).normSq : Rat) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b (a.val + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b a.val (by omega) : ℝ) by simpa using hcast]
      exact div_pos h1 h0
    have hpos_c :
        (0 : ℝ) <
          ((((Hex.GramSchmidt.Int.basis b).row ⟨i + c.val, by omega⟩).normSq : Rat) : ℝ) := by
      have hbn := Hex.GramSchmidt.Int.basis_normSq b hind (i + c.val) (by omega)
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hbn
      have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (i + c.val + 1) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_of_independent b hind (i + c.val + 1) (by omega)
      have h0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (i + c.val) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_of_independent b hind (i + c.val) (by omega)
      rw [show ((((Hex.GramSchmidt.Int.basis b).row ⟨i + c.val, by omega⟩).normSq : Rat) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b (i + c.val + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b (i + c.val) (by omega) : ℝ) by simpa using hcast]
      exact div_pos h1 h0
    have hlog := Real.log_le_log hpos_a htele_real
    rw [Real.log_mul (pow_ne_zero _ (ne_of_gt hα_pos)) (ne_of_gt hpos_c), Real.log_pow] at hlog
    dsimp only [f]
    linarith
  -- Express `k * gTilde b i hi` as the double sum of pairwise log-norm differences.
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hgtilde_mul :
      (k : ℝ) * gTilde b i hi =
        ∑ a : Fin i, ∑ c : Fin (k - i), (f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩) := by
    unfold gTilde
    have hdi : Real.log (Hex.GramSchmidt.Int.gramDet b i hi : ℝ) =
        ∑ a : Fin i, f ⟨a.val, by omega⟩ := log_gramDet_eq_sum b hind i hi
    have hdk : Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
        (∑ a : Fin i, f ⟨a.val, by omega⟩) + (∑ c : Fin (k - i), f ⟨i + c.val, by omega⟩) := by
      rw [log_gramDet_eq_sum b hind k le_rfl, sum_split_fin i hi f]
    rw [hdi, hdk]
    have hrhs :
        (∑ a : Fin i, ∑ c : Fin (k - i), (f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩)) =
          ((k - i : Nat) : ℝ) * (∑ a : Fin i, f ⟨a.val, by omega⟩) -
            (i : ℝ) * (∑ c : Fin (k - i), f ⟨i + c.val, by omega⟩) := by
      calc
        (∑ a : Fin i, ∑ c : Fin (k - i), (f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩))
            = ∑ a : Fin i, ((∑ _c : Fin (k - i), f ⟨a.val, by omega⟩) -
                ∑ c : Fin (k - i), f ⟨i + c.val, by omega⟩) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_sub_distrib _ _
        _ = (∑ a : Fin i, ((k - i : Nat) : ℝ) * f ⟨a.val, by omega⟩) -
              ∑ _a : Fin i, ∑ c : Fin (k - i), f ⟨i + c.val, by omega⟩ := by
              rw [Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((k - i : Nat) : ℝ) * (∑ a : Fin i, f ⟨a.val, by omega⟩) -
              (i : ℝ) * (∑ c : Fin (k - i), f ⟨i + c.val, by omega⟩) := by
              rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
    rw [hrhs, Nat.cast_sub hi]
    field_simp [hk_ne]
    ring
  have hsum_bound :
      (k : ℝ) * gTilde b i hi ≤
        (k : ℝ) * (lllLogSlope δ * martingaleWeight k i) := by
    calc
      (k : ℝ) * gTilde b i hi
          = ∑ a : Fin i, ∑ c : Fin (k - i), (f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩) :=
            hgtilde_mul
      _ ≤ ∑ a : Fin i, ∑ c : Fin (k - i),
            (((i + c.val) - a.val : Nat) : ℝ) * Real.log (1 / ((δ : ℝ) - 1 / 4)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hpair a c
      _ = (∑ a : Fin i, ∑ c : Fin (k - i), (((i + c.val) - a.val : Nat) : ℝ)) *
            Real.log (1 / ((δ : ℝ) - 1 / 4)) := by
            simp_rw [← Finset.sum_mul]
      _ = ((k : ℝ) * martingaleWeight k i / 2) * Real.log (1 / ((δ : ℝ) - 1 / 4)) := by
            rw [double_sum_gap hi]
      _ = (k : ℝ) * (lllLogSlope δ * martingaleWeight k i) := by
            unfold lllLogSlope; ring
  exact le_of_mul_le_mul_left hsum_bound hk_pos

/-- Classical `δ = 3/4` initial LLL defect bound: `g̃_i^{(0)} ≤ (ln 2 / 2) * w_i`. -/
theorem initial_lll_3_4_defect_bound {k : Nat} (b : Hex.Matrix Int k k) (hk : 1 ≤ k)
    (hind : b.independent) (hred : Hex.isLLLReduced b (3 / 4) (1 / 2)) (i : Nat) (hi : i ≤ k) :
    gTilde b i hi ≤ (Real.log 2 / 2) * martingaleWeight k i := by
  have h := initial_lll_defect_bound b hk hind (δ := 3 / 4) (by norm_num) (by norm_num) hred i hi
  rwa [lllLogSlope_threeQuarters] at h

/-! ## Section 4: Single-Step Recurrence, Tour Contraction, and `T`-Tour Convergence -/

/-- Logarithmic recurrence for one BKZ step at `start` (`start + 1 < k`):
`g̃_{start + 1}(b') ≤ ln(γ̄_s) + (1 - 1/s) g̃_{start}(b) + (1/s) g̃_{stop}(b)`. -/
theorem bkzStep_gTilde_le {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start : Nat) (hstart : start + 1 < k)
    (hgb_pos : (0 : ℝ) < (gammaBarRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    gTilde (bkzStep oracle δ hδ hδ' hk hβ b start hstart) (start + 1) (by omega) ≤
      Real.log (gammaBarRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hstart_lt : start < stop := by
    dsimp only [stop]
    omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hlen : stop - start ≤ β := by
    dsimp only [stop]
    omega
  have hs_eq : stop - start = s := by
    dsimp only [s, stop, blockLen]
    simp
  have hs2 : 2 ≤ s := by
    dsimp only [s, blockLen]
    omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z := oracle.choose b start stop hstart_lt hstop_le hlen
  let bIns := euclideanInsert b start stop z
  let b' := bkzStep oracle δ hδ hδ' hk hβ b start hstart
  have hb'_eq : b' = Hex.lllNative bIns δ hδ hδ' hk := rfl
  have hz_ne : z ≠ 0 := oracle.nonzero b hind start stop hstart_lt hstop_le hlen
  have hz_short := oracle.short b hind start stop hstart_lt hstop_le hlen
  have hpow_ins := euclideanInsert_gramDet_pow_le gammaBarRat b start stop hstart_lt hstop_le
    hind z hz_ne hz_short
  have hins_ind : bIns.independent :=
    euclideanInsert_independent b start stop z hind
  have hb'_ind : b'.independent := bkzStep_independent oracle δ hδ hδ' hk hβ b hind start hstart
  have hlll_le :
      (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
    exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind (start + 1) (by omega)
  have hpow_b' :
      (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
        (gammaBarRat s : ℝ) ^ s *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlll_le (stop - start)
    have h2 := h1.trans hpow_ins
    simpa only [hs_eq] using h2
  -- Take `Real.log` of both strictly positive sides.
  have hd'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_of_independent b' hb'_ind (start + 1) (by omega)
  have hd_start_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_of_independent b hind start (by omega)
  have hd_stop_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    exact_mod_cast gramDet_pos_of_independent b hind stop hstop_le
  have hlog_le := Real.log_le_log (pow_pos hd'_pos s) hpow_b'
  rw [Real.log_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos))) (ne_of_gt hd_stop_pos),
    Real.log_mul (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos)),
    Real.log_pow, Real.log_pow] at hlog_le
  -- Divide by `s > 0` and subtract `((start + 1) / k) * ln(d_k)`.
  have hdiv := (le_div_iff₀' hs_pos).mpr (by
    calc
      (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ)
          ≤ (s : ℝ) * Real.log (gammaBarRat s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gammaBarRat s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by omega : 1 ≤ s)]
            push_cast
            field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        Real.log (gammaBarRat s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    have hsimp :
        ((s : ℝ) * (Real.log (gammaBarRat s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ))) / (s : ℝ) =
        Real.log (gammaBarRat s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) :=
      mul_div_cancel_left₀ _ hs_ne
    rwa [hsimp] at hdiv
  have hfull :
      Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl :=
    bkzStep_fullDet oracle δ hδ hδ' hk hβ b hind start hstart
  have hstop_eq : (stop : ℝ) = (start : ℝ) + (s : ℝ) := by
    have hnat : stop = start + s := by omega
    exact_mod_cast hnat
  have hzero_drift :
      (1 - 1 / (s : ℝ)) * ((start : ℝ) / (k : ℝ)) + (1 / (s : ℝ)) * ((stop : ℝ) / (k : ℝ)) =
        ((start + 1 : Nat) : ℝ) / (k : ℝ) := by
    rw [hstop_eq]
    push_cast
    field_simp [hs_ne, hk_ne]
    ring
  have hdrift_mul :
      ((start + 1 : Nat) : ℝ) / (k : ℝ) *
        Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
      (1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
      (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) := by
    rw [← hzero_drift]; ring
  unfold gTilde
  rw [hfull]
  have hrhs_expand :
      Real.log (gammaBarRat s : ℝ) +
        (1 - 1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) -
            (start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
        (1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) -
            (stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) =
      (Real.log (gammaBarRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) -
      ((1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
       (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ))) := by
    ring
  rw [hrhs_expand, ← hdrift_mul]
  linarith

/-- Upward inductive invariant within a single BKZ tour (`m = 0, 1, ..., k - 1`):
1. Every already-processed prefix `r ≤ m` satisfies the contracted bound with `c' = (1 - 1/N) c`.
2. Every future right endpoint `r ≥ min (m + β) k` has `gramDet b_m r ≤ gramDet b r`. -/
theorem bkzTourPrefix_inv {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gammaBarRat k β r + c * martingaleWeight k r)
    (m : Nat) (hm : m ≤ k - 1) :
    let hk1 : 1 ≤ k := by omega
    let b_m := bkzTourPrefix oracle δ hδ hδ' hk1 hβ b m hm
    let c' := (1 - 1 / (bkzN k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gammaBarRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  have hk1 : 1 ≤ k := by omega
  let c' := (1 - 1 / (bkzN k β : ℝ)) * c
  have hc'_le : c' ≤ c := by
    dsimp only [c']
    have h1 := contractionFactor_le_one (k := k) (β := β) hk
    have hmul := mul_le_mul_of_nonneg_right h1 hc
    simpa only [one_mul] using hmul
  induction m with
  | zero =>
    refine ⟨fun r hr => ?_, fun r hr _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [bkzTourPrefix, gTilde_zero, gBar_zero, martingaleWeight_zero]
  | succ m ih =>
    have hm_prev : m ≤ k - 1 := by omega
    have hrec := ih hm_prev
    let b_m := bkzTourPrefix oracle δ hδ hδ' hk1 hβ b m hm_prev
    let b_next := bkzTourPrefix oracle δ hδ hδ' hk1 hβ b (m + 1) hm
    have hb_next_eq : b_next = bkzStep oracle δ hδ hδ' hk1 hβ b_m m (by omega) := rfl
    have hb_m_ind : b_m.independent :=
      bkzTourPrefix_independent oracle δ hδ hδ' hk1 hβ b hind m hm_prev
    have hb_next_ind : b_next.independent :=
      bkzTourPrefix_independent oracle δ hδ hδ' hk1 hβ b hind (m + 1) hm
    have hb_m_full :
        Hex.GramSchmidt.Int.gramDet b_m k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl :=
      bkzTourPrefix_fullDet oracle δ hδ hδ' hk1 hβ b hind m hm_prev
    have hb_next_full :
        Hex.GramSchmidt.Int.gramDet b_next k le_rfl = Hex.GramSchmidt.Int.gramDet b_m k le_rfl :=
      bkzStep_fullDet oracle δ hδ hδ' hk1 hβ b_m hb_m_ind m (by omega)
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · -- Active index `r = m + 1`: apply `bkzStep_gTilde_le`, IH(1) at `m`, IH(2) at `stop`.
        let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep := bkzStep_gTilde_le oracle δ hδ hδ' hk1 hβ b_m hb_m_ind m (by omega)
          (hgb_pos s hs2 hsβ)
        have hstop_eq : m + 1 - 1 + s = stop := by
          dsimp only [s, stop, blockLen]
          omega
        -- Left endpoint `m`: contracted already (`c' ≤ c`).
        have hleft : gTilde b_m m (by omega) ≤
            gBar gammaBarRat k β m + c * martingaleWeight k m := by
          have h1 := hrec.1 m le_rfl
          have hcw := mul_le_mul_of_nonneg_right hc'_le (martingaleWeight_nonneg k m)
          linarith
        -- Right endpoint `stop = min (m + β) k`: untouched (`≤ gramDet b stop`), use `hinit`.
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gammaBarRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          have hgt_le := gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le
          exact hgt_le.trans (hinit stop (Nat.min_le_right _ _))
        -- Combine with `gBar_supersolution` and `martingaleWeight_step_le`.
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup := gBar_supersolution gammaBarRat (k := k) (β := β) (i := m + 1)
          hβ (Nat.succ_pos m) (by omega)
        have hmart := martingaleWeight_step_le (k := k) (β := β) (i := m + 1)
          hβ (Nat.succ_pos m) (by omega)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by
          dsimp only [stop, blockLen]
          omega
        have hsup' :
            Real.log (gammaBarRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gammaBarRat k β m +
              (1 / (s : ℝ)) * gBar gammaBarRat k β stop ≤
              gBar gammaBarRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using hsup
        have hmart' :
            (1 - 1 / (s : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using hmart
        have hcomb1 :
            (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) ≤
              (1 - 1 / (s : ℝ)) * (gBar gammaBarRat k β m + c * martingaleWeight k m) :=
          mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 :
            (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) ≤
              (1 / (s : ℝ)) * (gBar gammaBarRat k β stop + c * martingaleWeight k stop) :=
          mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c :
            c * ((1 - 1 / (s : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop) ≤
            c * ((1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1)) :=
          mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gammaBarRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c']
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gammaBarRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep
          _ ≤ Real.log (gammaBarRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gammaBarRat k β m + c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gammaBarRat k β stop + c * martingaleWeight k stop) := by
                linarith
          _ = (Real.log (gammaBarRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gammaBarRat k β m +
                (1 / (s : ℝ)) * gBar gammaBarRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gammaBarRat k β (m + 1) +
                c * ((1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1)) := by
                linarith
          _ = gBar gammaBarRat k β (m + 1) +
                (1 - 1 / (bkzN k β : ℝ)) * c * martingaleWeight k (m + 1) := by ring
      · -- Earlier index `r ≤ m`: non-interference ensures `d_r` does not increase.
        have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le :
            Hex.GramSchmidt.Int.gramDet b_next r (by omega) ≤
              Hex.GramSchmidt.Int.gramDet b_m r (by omega) :=
          bkzStep_gramDet_le_outside oracle δ hδ hδ' hk1 hβ b_m hb_m_ind m (by omega)
            r (by omega) (Or.inl hr_le_m)
        have hgt_le := gTilde_mono hb_next_ind hb_next_full (by omega : r ≤ k) hdet_le
        exact hgt_le.trans (hrec.1 r hr_le_m)
    · -- Right tail `r ≥ min (m + 1 + β) k ≥ min (m + β) k`: non-interference + IH(2).
      have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      have hdet_step :=
        bkzStep_gramDet_le_outside oracle δ hδ hδ' hk1 hβ b_m hb_m_ind m (by omega)
          r hr (Or.inr hmin_prev)
      exact hdet_step.trans (hrec.2 r hr hmin_prev)

/-- **One-tour contraction theorem**: a full BKZ tour contracts the martingale excess by
`(1 - 1 / N(k, β))` uniformly at every prefix `0 ≤ r ≤ k`. -/
theorem bkzTour_contraction {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gammaBarRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde (bkzTour oracle δ hδ hδ' (by omega) hβ b) r hr ≤
        gBar gammaBarRat k β r +
          ((1 - 1 / (bkzN k β : ℝ)) * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]
    simp
  · have hinv := bkzTourPrefix_inv oracle δ hδ hδ' hk hβ hgb_pos b hind c hc hinit (k - 1) le_rfl
    exact hinv.1 r (by omega)

/-- **`T`-tour potential bound**: after initial `Hex.lllNative` and `T` BKZ tours,
`g̃_r^{(T)} ≤ ḡ_r + (1 - 1 / N(k, β))^T * (ln(1 / (δ - 1/4)) / 2) * w_r` for all `0 ≤ r ≤ k`. -/
theorem bkzRun_gTilde_le {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gammaBarRat β : ℝ))
    (b : Hex.Matrix Int k k) (hind : b.independent) (T : Nat) :
    ∀ r (hr : r ≤ k),
      gTilde (bkzRun oracle δ hδ hδ' (by omega) hβ b T) r hr ≤
        gBar gammaBarRat k β r +
          ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  have hk1 : 1 ≤ k := by omega
  induction T with
  | zero =>
    intro r hr
    simp only [bkzRun, pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b δ hδ hδ' hk1 hind
    have hred0 := Hex.lllNative_isLLLReduced b δ hδ hδ' hk1 hind
    have hdef := initial_lll_defect_bound _ hk1 hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gammaBarRat) (k := k) hβ hgb_beta r
    linarith
  | succ T ih =>
    intro r hr
    have hc_nn : 0 ≤ (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (contractionFactor_nonneg hk) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRun_independent oracle δ hδ hδ' hk1 hβ b hind T
    have hstep := bkzTour_contraction oracle δ hδ hδ' hk hβ hgb_pos
      (bkzRun oracle δ hδ hδ' hk1 hβ b T) hindT _ hc_nn ih r hr
    have hpow :
        (1 - 1 / (bkzN k β : ℝ)) * ((1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) =
          (1 - 1 / (bkzN k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by
      rw [pow_succ]; ring
    simpa only [bkzRun, hpow] using hstep

/-- **Main closed-form `g̃_1^{(T)}` convergence theorem**:
`g̃_1^{(T)} ≤ (k - 1) * μ_β + D_β / k + (k - 1) * (1 - 1 / N(k, β))^T * (ln(1 / (δ - 1/4)) / 2)`. -/
theorem bkzRun_gTilde_one_le {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gammaBarRat β : ℝ))
    (b : Hex.Matrix Int k k) (hind : b.independent) (T : Nat) :
    gTilde (bkzRun oracle δ hδ hδ' (by omega) hβ b T) 1 (by omega) ≤
      ((k : ℝ) - 1) * muBeta gammaBarRat β +
      dBeta gammaBarRat β / (k : ℝ) +
      ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ := by
  have h := bkzRun_gTilde_le oracle δ hδ hδ' hk hβ hgb_pos hgb_beta b hind T 1 (by omega)
  have h1lt : 1 < k := by omega
  have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one (by omega)
  have hgbar1 :
      gBar gammaBarRat k β 1 =
        muBeta gammaBarRat β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gammaBarRat β := by
    simp [gBar, h1lt, hw1]
  rw [hgbar1, hw1] at h
  exact h.trans_eq (by ring)

/-- Specialization of `bkzRun_gTilde_one_le` to classical `δ = 3/4`:
`g̃_1^{(T)} ≤ (k - 1) * μ_β + D_β / k + (k - 1) * (1 - 1 / N(k, β))^T * (ln 2 / 2)`. -/
theorem bkzRun_gTilde_one_le_threeQuarters {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gammaBarRat β : ℝ))
    (b : Hex.Matrix Int k k) (hind : b.independent) (T : Nat) :
    gTilde (bkzRun oracle (3 / 4) (by norm_num) (by norm_num) (by omega) hβ b T) 1 (by omega) ≤
      ((k : ℝ) - 1) * muBeta gammaBarRat β +
      dBeta gammaBarRat β / (k : ℝ) +
      ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * (Real.log 2 / 2) := by
  have h := bkzRun_gTilde_one_le oracle (3 / 4) (by norm_num) (by norm_num) hk hβ
    hgb_pos hgb_beta b hind T
  rwa [lllLogSlope_threeQuarters] at h

/-! ## Section 5: All Three Regimes and Conversion to `HermiteShortVector` -/

/-- Closed-form BKZ Hermite length factor bound in dimension `k` for block size `β`,
tour count `T`, and LLL parameter `δ`:
- `k = 1`: `1`
- `2 ≤ k ≤ β`: `√(gammaBarRat k)`
- `k > β`: `exp(((k - 1) μ_β + D_β / k + (k - 1) (1 - 1 / N(k, β))^T * (ln(1/(δ - 1/4)) / 2)) / 2)`. -/
noncomputable def bkzHermiteBound (gammaBarRat : Nat → Rat) (δ : Rat)
    (k β T : Nat) : ℝ :=
  if k = 1 then
    1
  else if k ≤ β then
    Real.sqrt (gammaBarRat k : ℝ)
  else
    Real.exp
      ((((k : ℝ) - 1) * muBeta gammaBarRat β +
        dBeta gammaBarRat β / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2)

/-- Challenge columns become the row basis expected by the exact LLL core.
Definitionally equal to `HermiteSVP.LLLInputBasis.fromBasis`. -/
abbrev bkzFromBasis {n : Nat} (basis : Basis n) : Hex.Matrix Int n n :=
  HexMatrixTheory.matrixEquiv.symm basis.transpose

theorem bkzMatrix_fromBasis {n : Nat} (basis : Basis n) :
    HexMatrixTheory.matrixEquiv (bkzFromBasis basis) = basis.transpose :=
  Equiv.apply_symm_apply _ _

private theorem bkzGram_matrix {n m : Nat} (b : Hex.Matrix Int n m) :
    HexMatrixTheory.matrixEquiv (Hex.Matrix.gramMatrix b) =
      HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose := by
  ext i j
  rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_gramMatrix,
    Matrix.mul_apply, HexMatrixTheory.dotProduct_eq]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.transpose_apply]
  grind

/-- The full native Gram determinant is the square of the integer determinant. -/
theorem bkzGramDet_square {n : Nat} (b : Hex.Matrix Int n n) :
    (Hex.GramSchmidt.Int.gramDet b n le_rfl : Int) =
      (HexMatrixTheory.matrixEquiv b).det ^ 2 := by
  have full : HexMatrixTheory.matrixEquiv
      (Hex.GramSchmidt.leadingGramMatrixInt b n le_rfl) =
      HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose := by
    rw [Hex.GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram,
      HexMatrixTheory.matrixEquiv_principalSubmatrix, bkzGram_matrix]
    rfl
  unfold Hex.GramSchmidt.Int.gramDet
  rw [HexMatrixTheory.bareiss_eq_mathlib_det, full, Matrix.det_mul, Matrix.det_transpose,
    Int.toNat_of_nonneg (mul_self_nonneg _)]
  ring

theorem bkzFromBasis_gramDet {n : Nat} (basis : Basis n) :
    (Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) n le_rfl : Int) = basis.det ^ 2 := by
  rw [bkzGramDet_square, bkzMatrix_fromBasis, Matrix.det_transpose]

private theorem gramSchmidtNormProduct_eq_zero_of_prefix_zero {n m : Nat}
    (b : Hex.Matrix Int n m) {r : Nat} (hr : r ≤ n)
    (hzero : Hex.GramSchmidt.Int.gramSchmidtNormProduct b r hr = 0) :
    ∀ t (ht : t ≤ n), r ≤ t → Hex.GramSchmidt.Int.gramSchmidtNormProduct b t ht = 0 := by
  intro t
  induction t with
  | zero =>
    intro ht hrt
    have hr0 : r = 0 := Nat.le_zero.mp hrt
    subst hr0
    exact hzero
  | succ t ih =>
    intro ht hrt
    rcases Nat.eq_or_lt_of_le hrt with rfl | hlt
    · exact hzero
    · rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ b t ht,
        ih (Nat.le_of_succ_le ht) (by omega), zero_mul]

/-- Nonsingular square integer matrices have positive leading Gram determinants. -/
theorem bkzIndependent_of_det {n : Nat} (b : Hex.Matrix Int n n)
    (nonzero : (HexMatrixTheory.matrixEquiv b).det ≠ 0) : b.independent := by
  intro r
  by_contra hnot
  have hzero_nat : Hex.GramSchmidt.Int.gramDet b (r.val + 1) (Nat.succ_le_of_lt r.isLt) = 0 := by
    omega
  have hzero_prod :
      Hex.GramSchmidt.Int.gramSchmidtNormProduct b (r.val + 1) (Nat.succ_le_of_lt r.isLt) = 0 := by
    rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ b r.val (Nat.succ_le_of_lt r.isLt),
      ← Hex.GramSchmidt.Int.gramDet_succ_rat b r.val (Nat.succ_le_of_lt r.isLt), hzero_nat]
    simp
  have hfull_prod : Hex.GramSchmidt.Int.gramSchmidtNormProduct b n le_rfl = 0 :=
    gramSchmidtNormProduct_eq_zero_of_prefix_zero b (Nat.succ_le_of_lt r.isLt) hzero_prod
      n le_rfl (Nat.succ_le_of_lt r.isLt)
  have hfull_det : (Hex.GramSchmidt.Int.gramDet b n le_rfl : Rat) = 0 := by
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := r.isLt; omega⟩
    subst hn'
    rw [Hex.GramSchmidt.Int.gramDet_succ_rat b n' le_rfl,
      ← Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ b n' le_rfl]
    exact hfull_prod
  have hfull_nat : Hex.GramSchmidt.Int.gramDet b n le_rfl = 0 := by exact_mod_cast hfull_det
  have hsq : (HexMatrixTheory.matrixEquiv b).det ^ 2 = 0 := by
    rw [← bkzGramDet_square b, hfull_nat]
    rfl
  exact nonzero (sq_eq_zero_iff.mp hsq)

theorem bkzFromBasis_independent {n : Nat} (basis : Basis n) (nonzero : basis.det ≠ 0) :
    (bkzFromBasis basis).independent := by
  apply bkzIndependent_of_det
  rw [bkzMatrix_fromBasis, Matrix.det_transpose]
  exact nonzero

/-- Native row-lattice membership gives the required column-lattice coefficients. -/
theorem bkzMemLattice_to_input {n : Nat} (basis : Basis n) (v : _root_.Vector Int n)
    (member : Hex.Matrix.memLattice (bkzFromBasis basis) v) :
    InLattice basis (fun i => v[i]) := by
  rcases member with ⟨coefficients, combination⟩
  refine ⟨fun i => coefficients[i], fun i => ?_⟩
  have entry := congrArg (fun w : _root_.Vector Int n => w[i]) combination
  change (coefficients * bkzFromBasis basis)[i] = v[i] at entry
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at entry
  change (∑ j : Fin n, ((bkzFromBasis basis).col i)[j] * coefficients[j]) = v[i] at entry
  change v[i] = ∑ j : Fin n, basis i j * coefficients[j]
  calc
    _ = ∑ j : Fin n, ((bkzFromBasis basis).col i)[j] * coefficients[j] := entry.symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Hex.Matrix.getElem_col, ← HexMatrixTheory.matrixEquiv_apply, bkzMatrix_fromBasis]
      rfl

/-- Independence excludes the zero vector as the first output row. -/
theorem bkzFirst_nonzero {n m : Nat} (b : Hex.Matrix Int n m) (positive : 0 < n)
    (independent : b.independent) : (fun i => (b.row ⟨0, positive⟩)[i]) ≠ (0 : HermiteSVP.Vector m) := by
  have positiveNorm : 0 < (bkzRowNorm b ⟨0, positive⟩ : Rat) := by
    rw [bkzRowNorm_eq, ← Hex.Internal.LLLCore.basisNormSq_zero b positive]
    change 0 < ((Hex.GramSchmidt.Int.basis b).row ⟨0, positive⟩).normSq
    rw [Hex.GramSchmidt.Int.basis_normSq b independent 0 positive,
      Hex.GramSchmidt.Int.gramDet_zero]
    simpa using (show (0 : Rat) < Hex.GramSchmidt.Int.gramDet b 1 (by omega) by
      exact_mod_cast independent ⟨0, positive⟩)
  intro zeroVector
  have each (i : Fin m) : (b.row ⟨0, positive⟩)[i] = 0 := congrFun zeroVector i
  have zeroNorm : bkzRowNorm b ⟨0, positive⟩ = 0 := by simp [bkzRowNorm, each]
  simp only [zeroNorm, Int.cast_zero, lt_self_iff_false] at positiveNorm

/-- The first leading Gram determinant `gramDet b 1` equals the squared norm of row 0. -/
theorem gramDet_one_eq_rowNorm {k m : Nat} (b : Hex.Matrix Int k m)
    (hk : 0 < k) (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b 1 hk : ℝ) = (bkzRowNorm b ⟨0, hk⟩ : ℝ) := by
  have hrat : (Hex.GramSchmidt.Int.gramDet b 1 hk : Rat) = (bkzRowNorm b ⟨0, hk⟩ : Rat) := by
    have h1 := Hex.GramSchmidt.Int.basis_normSq b hind 0 hk
    rw [Hex.GramSchmidt.Int.gramDet_zero] at h1
    have h2 := Hex.Internal.LLLCore.basisNormSq_zero b hk
    unfold Hex.Internal.LLLCore.basisNormSq at h2
    rw [h2, ← bkzRowNorm_eq] at h1
    simpa using h1.symm
  have hcast := congrArg (fun q : Rat => (q : ℝ)) hrat
  simpa using hcast

/-- Convert a real `gramDet b 1 ≤ C^2 * (gramDet b k)^(1/k)` bound into `HermiteLengthBound`. -/
theorem hermiteLengthBound_of_gramDet_one_le {k : Nat} (hk : 1 ≤ k)
    (basis : Basis k) (b : Hex.Matrix Int k k) (hind : b.independent)
    (hfull : Hex.GramSchmidt.Int.gramDet b k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : (Hex.GramSchmidt.Int.gramDet b 1 hk : ℝ) ≤
      C ^ 2 * (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    {gammaNum gammaDen : Nat} (hgamma : C ≤ (gammaNum : ℝ) / (gammaDen : ℝ)) :
    HermiteLengthBound gammaNum gammaDen basis (fun i => (b.row ⟨0, hk⟩)[i]) := by
  let v : HermiteSVP.Vector k := fun i => (b.row ⟨0, hk⟩)[i]
  have hsq_eq : (squaredNorm v : ℝ) = (Hex.GramSchmidt.Int.gramDet b 1 hk : ℝ) := by
    change (bkzRowNorm b ⟨0, hk⟩ : ℝ) = _
    exact (gramDet_one_eq_rowNorm b hk hind).symm
  have hdk_eq : (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) = (|basis.det| : ℝ) ^ 2 := by
    rw [hfull]
    have hfrom : (Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl : ℝ) =
        (basis.det : ℝ) ^ 2 := by
      exact_mod_cast bkzFromBasis_gramDet basis
    rw [hfrom]
    simp only [sq_abs]
  have hD_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  have hrpow_eq :
      ((|basis.det| : ℝ) ^ 2) ^ ((1 : ℝ) / (k : ℝ)) =
        ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast (|basis.det| : ℝ) 2, ← Real.rpow_mul hD_nn,
      ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hD_nn]
    congr 1
    rw [one_div]
    ring
  have hv_le : (squaredNorm v : ℝ) ≤ (C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    rw [hsq_eq]
    calc
      (Hex.GramSchmidt.Int.gramDet b 1 hk : ℝ)
          ≤ C ^ 2 * (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := hbound
      _ = C ^ 2 * ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by rw [hdk_eq, hrpow_eq]
      _ = (C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (squaredNorm v : ℝ) ≤ C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
    have hrhs_nn : 0 ≤ C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) :=
      mul_nonneg hC (Real.rpow_nonneg hD_nn _)
    calc
      Real.sqrt (squaredNorm v : ℝ)
          ≤ Real.sqrt ((C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) := Real.sqrt_le_sqrt hv_le
      _ = C * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := Real.sqrt_sq hrhs_nn
  unfold HermiteLengthBound
  exact hsqrt_le.trans (mul_le_mul_of_nonneg_right hgamma (Real.rpow_nonneg hD_nn _))

/-- Regime 1 (`k = 1`): `‖b_0‖₂ = |det B|^{1/1}`, achieving `HermiteLengthBound` for any `γ ≥ 1`. -/
theorem bkzRun_hermiteLengthBound_dim1 {β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle 1 β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hβ : 2 ≤ β)
    (basis : Basis 1) (hdet : basis.det ≠ 0) (T : Nat)
    {gammaNum gammaDen : Nat} (hgamma : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ)) :
    HermiteLengthBound gammaNum gammaDen basis
      (fun i => ((bkzRun oracle δ hδ hδ' (le_refl 1) hβ
        (bkzFromBasis basis) T).row ⟨0, Nat.zero_lt_one⟩)[i]) := by
  let bOut := bkzRun oracle δ hδ hδ' (le_refl 1) hβ (bkzFromBasis basis) T
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRun_independent oracle δ hδ hδ' (le_refl 1) hβ _ hind0 T
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut 1 le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) 1 le_rfl :=
    bkzRun_fullDet oracle δ hδ hδ' (le_refl 1) hβ _ hind0 T
  apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
    (C := 1) zero_le_one _ hgamma
  simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]

/-- Helper for Regime 2: after step `start = 0` of a tour, remaining steps `start ≥ 1` never
increase `gramDet _ 1`. -/
private theorem bkzTourPrefix_gramDet_one_le_step1 {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ k - 1) :
    Hex.GramSchmidt.Int.gramDet
        (bkzTourPrefix oracle δ hδ hδ' (by omega) hβ b m hm) 1 (by omega) ≤
      Hex.GramSchmidt.Int.gramDet
        (bkzTourPrefix oracle δ hδ hδ' (by omega) hβ b 1 (by omega)) 1 (by omega) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with h0 | hmpos
    · subst h0; exact le_rfl
    · simp only [bkzTourPrefix]
      have hprev_ind := bkzTourPrefix_independent oracle δ hδ hδ' (by omega) hβ b hind m (by omega)
      have hstep := bkzStep_gramDet_le_outside oracle δ hδ hδ' (by omega) hβ _ hprev_ind m
        (by omega) 1 (by omega) (Or.inl hmpos)
      exact hstep.trans (ih hmpos (by omega))

/-- Regime 2 (`2 ≤ k ≤ β`, `T ≥ 1`): the last tour's `start = 0` step achieves
`d_1^k ≤ (gammaBarRat k)^k * d_k`, giving `HermiteLengthBound` with `√(gammaBarRat k)`. -/
theorem bkzRun_hermiteLengthBound_small {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hkβ : k ≤ β) (hβ : 2 ≤ β)
    (hgb_nn : (0 : ℝ) ≤ (gammaBarRat k : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0) (T : Nat) (hT : 1 ≤ T)
    {gammaNum gammaDen : Nat}
    (hgamma : Real.sqrt (gammaBarRat k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ)) :
    HermiteLengthBound gammaNum gammaDen basis
      (fun i => ((bkzRun oracle δ hδ hδ' (by omega) hβ
        (bkzFromBasis basis) T).row ⟨0, by omega⟩)[i]) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  let b0 := bkzRun oracle δ hδ hδ' hk1 hβ (bkzFromBasis basis) T'
  let bOut := bkzRun oracle δ hδ hδ' hk1 hβ (bkzFromBasis basis) (T' + 1)
  have hind_init := bkzFromBasis_independent basis hdet
  have hind0 : b0.independent := bkzRun_independent oracle δ hδ hδ' hk1 hβ _ hind_init T'
  have hindOut : bOut.independent :=
    bkzRun_independent oracle δ hδ hδ' hk1 hβ _ hind_init (T' + 1)
  have hfull0 : Hex.GramSchmidt.Int.gramDet b0 k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRun_fullDet oracle δ hδ hδ' hk1 hβ _ hind_init T'
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRun_fullDet oracle δ hδ hδ' hk1 hβ _ hind_init (T' + 1)
  -- Step `start = 0` of tour `T' + 1` covers the full block `[0, k)`.
  let bStep1 := bkzTourPrefix oracle δ hδ hδ' hk1 hβ b0 1 (by omega)
  have hstep1_eq : bStep1 = bkzStep oracle δ hδ hδ' hk1 hβ b0 0 (by omega) := rfl
  have hmin_eq : min (0 + β) k = k := by omega
  have hstart_lt : 0 < min (0 + β) k := by omega
  have hstop_le : min (0 + β) k ≤ k := Nat.min_le_right _ _
  have hlen : min (0 + β) k - 0 ≤ β := by omega
  let z := oracle.choose b0 0 (min (0 + β) k) hstart_lt hstop_le hlen
  let bIns := euclideanInsert b0 0 (min (0 + β) k) z
  have hins_ind : bIns.independent :=
    euclideanInsert_independent b0 0 (min (0 + β) k) z hind0
  have hpow_ins := euclideanInsert_gramDet_pow_le gammaBarRat b0 0 (min (0 + β) k)
    hstart_lt hstop_le hind0 z
    (oracle.nonzero b0 hind0 0 (min (0 + β) k) hstart_lt hstop_le hlen)
    (oracle.short b0 hind0 0 (min (0 + β) k) hstart_lt hstop_le hlen)
  have hstep1_le_ins :
      (Hex.GramSchmidt.Int.gramDet bStep1 1 hk1 : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet bIns 1 hk1 : ℝ) := by
    exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk1 hins_ind 1 hk1
  have hout_le_step1 :
      (Hex.GramSchmidt.Int.gramDet bOut 1 hk1 : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet bStep1 1 hk1 : ℝ) := by
    exact_mod_cast bkzTourPrefix_gramDet_one_le_step1 oracle δ hδ hδ' hk hβ b0 hind0
      (k - 1) (by omega) le_rfl
  have hpow_out :
      (Hex.GramSchmidt.Int.gramDet bOut 1 hk1 : ℝ) ^ k ≤
        (gammaBarRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
    have hchain := pow_le_pow_left₀ (Nat.cast_nonneg _) (hout_le_step1.trans hstep1_le_ins)
      (min (0 + β) k - 0)
    have hpow := hchain.trans hpow_ins
    have hsub_eq : min (0 + β) k - 0 = k := by omega
    have hdet_stop :
        Hex.GramSchmidt.Int.gramDet b0 (min (0 + β) k) hstop_le =
          Hex.GramSchmidt.Int.gramDet bOut k le_rfl := by
      rw [Hex.GramSchmidt.Int.gramDet_subst_val b0 (min (0 + β) k) k hstop_le le_rfl hmin_eq,
        hfull0, ← hfullOut]
    rw [hdet_stop, Hex.GramSchmidt.Int.gramDet_zero] at hpow
    simpa only [hsub_eq, Nat.cast_one, one_pow, mul_one] using hpow
  -- Take `k`-th roots to reach `d_1 ≤ (√(gammaBarRat k))^2 * d_k^(1/k)`.
  have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
  have hrhs_pow :
      ((gammaBarRat k : ℝ) *
        (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
      (gammaBarRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
  have hd1_le :
      (Hex.GramSchmidt.Int.gramDet bOut 1 hk1 : ℝ) ≤
        (Real.sqrt (gammaBarRat k : ℝ)) ^ 2 *
          (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [Real.sq_sqrt hgb_nn]
    apply le_of_pow_le_pow_left₀ (n := k) (by omega)
      (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
    rw [hrhs_pow]
    exact hpow_out
  exact hermiteLengthBound_of_gramDet_one_le hk1 basis bOut hindOut hfullOut
    (Real.sqrt_nonneg _) hd1_le hgamma

/-- Regime 3 (`k ≥ 2`, `β ≥ 2`, in particular `k > β ≥ 2`): convert `bkzRun_gTilde_one_le`
into `HermiteLengthBound`. -/
theorem bkzRun_hermiteLengthBound_large {k β : Nat} {gammaBarRat : Nat → Rat}
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 2 ≤ k) (hβ : 2 ≤ β)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gammaBarRat β : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0) (T : Nat)
    {gammaNum gammaDen : Nat}
    (hgamma :
      Real.exp
        ((((k : ℝ) - 1) * muBeta gammaBarRat β +
          dBeta gammaBarRat β / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
      (gammaNum : ℝ) / (gammaDen : ℝ)) :
    HermiteLengthBound gammaNum gammaDen basis
      (fun i => ((bkzRun oracle δ hδ hδ' (by omega) hβ
        (bkzFromBasis basis) T).row ⟨0, by omega⟩)[i]) := by
  have hk1 : 1 ≤ k := by omega
  let bOut := bkzRun oracle δ hδ hδ' hk1 hβ (bkzFromBasis basis) T
  have hind_init := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRun_independent oracle δ hδ hδ' hk1 hβ _ hind_init T
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRun_fullDet oracle δ hδ hδ' hk1 hβ _ hind_init T
  let B : ℝ :=
    ((k : ℝ) - 1) * muBeta gammaBarRat β +
    dBeta gammaBarRat β / (k : ℝ) +
    ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ
  have hgt : gTilde bOut 1 hk1 ≤ B :=
    bkzRun_gTilde_one_le oracle δ hδ hδ' hk hβ hgb_pos hgb_beta _ hind_init T
  have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk1 : ℝ) := by
    exact_mod_cast gramDet_pos_of_independent bOut hindOut 1 hk1
  have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
    exact_mod_cast gramDet_pos_of_independent bOut hindOut k le_rfl
  have hlog_le :
      Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk1 : ℝ) ≤
        B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
    unfold gTilde at hgt
    simpa only [Nat.cast_one] using (sub_le_iff_le_add.mp hgt)
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
  have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  have hexp_dk :
      Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
        (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
  rw [hexp_B, hexp_dk] at hexp_le
  exact hermiteLengthBound_of_gramDet_one_le hk1 basis bOut hindOut hfullOut
    (Real.exp_nonneg _) hexp_le hgamma

/-- **Unified `HermiteShortVector` theorem for primal BKZ**:
for any cutoff `n`, dimension `1 ≤ k ≤ n`, block size `β ≥ 2`, tour count `T ≥ 1`,
LLL parameter `1/4 < δ ≤ 1`, and rational target `gammaNum / gammaDen` dominating
`max_{1 ≤ j ≤ n} bkzHermiteBound gammaBarRat δ j β T`, the first row of `bkzRun` satisfies
`HermiteShortVector gammaNum gammaDen basis output`. -/
theorem bkzRun_hermiteShortVector
    {n k β : Nat} (gammaBarRat : Nat → Rat)
    (oracle : BlockSvpOracle k β gammaBarRat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hβ : 2 ≤ β)
    (T : Nat) (hT : 1 ≤ T)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gammaBarRat β : ℝ))
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBound gammaBarRat δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0) :
    HermiteShortVector gammaNum gammaDen basis
      (fun i => ((bkzRun oracle δ hδ hδ' hk hβ
        (bkzFromBasis basis) T).row ⟨0, hk⟩)[i]) := by
  let bOut := bkzRun oracle δ hδ hδ' hk hβ (bkzFromBasis basis) T
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRun_independent oracle δ hδ hδ' hk hβ _ hind0 T
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRun_memLattice_iff oracle δ hδ hδ' hk hβ (bkzFromBasis basis) T _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBound] using hgk
      exact bkzRun_hermiteLengthBound_dim1 oracle δ hδ hδ' hβ basis hdet T h1
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsmall : Real.sqrt (gammaBarRat k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBound, hk1, hkβ] using hgk
        exact bkzRun_hermiteLengthBound_small oracle δ hδ hδ' hk2 hkβ hβ
          (le_of_lt (hgb_pos k hk2 hkβ)) basis hdet T hT hsmall
      · have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gammaBarRat β +
                dBeta gammaBarRat β / (k : ℝ) +
                ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
            (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBound, hk1, hkβ] using hgk
        exact bkzRun_hermiteLengthBound_large oracle δ hδ hδ' hk2 hβ hgb_pos hgb_beta
          basis hdet T hlarge

/-- Specialization of `bkzRun_hermiteShortVector` to classical `δ = 3/4`. -/
theorem bkzRun_hermiteShortVector_threeQuarters
    {n k β : Nat} (gammaBarRat : Nat → Rat)
    (oracle : BlockSvpOracle k β gammaBarRat)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hβ : 2 ≤ β)
    (T : Nat) (hT : 1 ≤ T)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gammaBarRat β : ℝ))
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBound gammaBarRat (3 / 4) j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0) :
    HermiteShortVector gammaNum gammaDen basis
      (fun i => ((bkzRun oracle (3 / 4) (by norm_num) (by norm_num) hk hβ
        (bkzFromBasis basis) T).row ⟨0, hk⟩)[i]) :=
  bkzRun_hermiteShortVector gammaBarRat oracle (3 / 4) (by norm_num) (by norm_num)
    hk hkn hβ T hT hgb_pos hgb_beta gammaNum gammaDen hgamma basis hdet

end HermiteSVP.Bkz
