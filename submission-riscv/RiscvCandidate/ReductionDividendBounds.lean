import RiscvCandidate.GramSchmidtCap
import RiscvCandidate.MainReduceNative

/-!
Earlier size-reduced rows bound the update of an active Gram-Schmidt
coefficient relative to its own Gram determinant. This bounds the dividend
for nearest-quotient division throughout a concrete descending sweep.
-/
namespace HermiteSVP.RiscvCandidate

set_option maxRecDepth 10000

open Hex Hex.Internal Hex.Internal.LLLState

theorem nativeNext_preserves_prefixReduced {n m : Nat} (position position' : NativePosition n m)
    (good : position.Good) (reduced : prefixLLLReduced position.state.b position.index (77 / 96))
    (step : nativeNext position = some position') :
    prefixLLLReduced position'.state.b position'.index (77 / 96) := by
  rcases position with ⟨s, k, hk, hkn⟩
  have valid : s.Valid := good.1
  have independent : s.b.independent := good.2
  by_cases done : k = n
  · simp [nativeNext, done] at step
  · have running : k < n := by omega
    have positive : 0 < k := by omega
    have rowPrefix := sizeReduce_prefixLLLReduced s k (77 / 96) reduced
    simp only [nativeNext, done, ↓reduceDIte] at step
    split at step
    · rename_i passes
      cases Option.some.inj step
      apply prefixLLLReduced.advance running rowPrefix
      · intro j hj
        exact sizeReduce_size_reduced s k running valid independent j hj
      · intro _
        have sv := LLLState.sizeReduce_valid s k valid
        have si := LLLState.sizeReduce_independent s k independent valid sv
        have condition := HexLLLTheory.lovasz_check_iff_isLLLReduced_pair
          (s.sizeReduce k) k running positive sv si (δ := 77 / 96) (by norm_num) (by norm_num)
        have num : (77 / 96 : Rat).num = 77 := by norm_num
        have den : (77 / 96 : Rat).den = 96 := by norm_num
        apply condition.mp
        rw [num, den]
        exact passes
    · cases Option.some.inj step
      exact swapStep_prefixLLLReduced (s.sizeReduce k) k (77 / 96) rowPrefix

theorem nativeOuter_prefixReduced {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (independent : basis.independent) (fuel : Nat) :
    prefixLLLReduced (nativeOuter basis hn fuel).state.b (nativeOuter basis hn fuel).index (77 / 96) := by
  induction fuel with
  | zero => exact prefixLLLReduced_one _ _
  | succ fuel ih =>
    have successor :
        nativeOuter basis hn (fuel + 1) = loopWithin nativeNext 1 (nativeOuter basis hn fuel) := by
      unfold nativeOuter
      rw [loopWithin_add]
    rw [successor]
    cases step : nativeNext (nativeOuter basis hn fuel) with
    | none => simpa only [loopWithin, step] using ih
    | some next =>
      simpa only [loopWithin, step] using
        nativeNext_preserves_prefixReduced _ _ (nativeOuter_good basis hn independent fuel) ih step

open MainExecution

private theorem nearestQuotient_residue_le (a : Int) (d : Nat) (positive : 0 < d) :
    2 * (a - LLLState.nearestQuotient a d * (d : Int)).natAbs ≤ d := by
  let q := LLLState.nearestQuotient a d
  let t : Int := 2 * a + d
  let v : Int := 2 * d
  have dpos : (0 : Int) < d := by exact_mod_cast positive
  have vpos : 0 < v := by dsimp [v]; omega
  have lower := Int.fmod_nonneg_of_pos t vpos
  have upper := Int.fmod_lt_of_pos t vpos
  have identity : Int.fmod t v = t - q * v := by
    dsimp [q, t, v, LLLState.nearestQuotient]
    rw [Int.fmod_def]
    ring
  rw [identity] at lower upper
  have form : t - q * v = 2 * (a - q * (d : Int)) + d := by
    dsimp [t, v]
    ring
  rw [← Nat.cast_le (α := Int)]
  change (2 : Int) * ((a - q * (d : Int)).natAbs : Int) ≤ (d : Int)
  rw [Int.natCast_natAbs, ← (show |(2 : Int)| = 2 by decide), ← abs_mul, abs_le]
  rw [form] at lower upper
  constructor <;> omega

private theorem nearestQuotient_scaled_bound (a : Int) (d cap : Nat) (positive : 0 < d)
    (bound : a.natAbs ≤ d * cap) : (LLLState.nearestQuotient a d).natAbs ≤ cap := by
  let q := LLLState.nearestQuotient a d
  have triangle := Int.natAbs_sub_le a (a - q * (d : Int))
  rw [show a - (a - q * (d : Int)) = q * (d : Int) by ring,
    Int.natAbs_mul, Int.natAbs_natCast] at triangle
  have remBound := nearestQuotient_residue_le a d positive
  have doubled := Nat.mul_le_mul_left 2 triangle
  have budget : 2 * (q.natAbs * d) ≤ 2 * (d * cap) + d := by
    change 2 * (a - q * (d : Int)).natAbs ≤ d at remBound
    omega
  by_contra! tooLarge
  change cap < q.natAbs at tooLarge
  have larger := Nat.mul_le_mul_right d (Nat.succ_le_of_lt tooLarge)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm cap d] at larger
  omega

def reductionDivisor {n m : Nat} (s : LLLState n m) (j : Fin n) : Nat :=
  s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

def RowScaledBound {n m : Nat} (s : LLLState n m) (k : Fin n) (A : Nat) : Prop :=
  ∀ j : Fin n, j.val < k.val → ((s.ν.getRow k).get j).natAbs ≤ reductionDivisor s j * A

def EarlierRowsScaled {n m : Nat} (s : LLLState n m) (k : Fin n) : Prop :=
  ∀ i : Fin n, i.val < k.val → ∀ j : Fin n, j.val < i.val →
    2 * ((s.ν.getRow i).get j).natAbs ≤ reductionDivisor s j

private theorem earlierRowsScaled_of_prefix {n m : Nat} (s : LLLState n m) (k : Fin n)
    (valid : s.Valid) (reduced : prefixLLLReduced s.b k.val (77/96)) :
    EarlierRowsScaled s k := by
  intro i hi j hj
  have coeff := HexLLLTheory.lllState_ν_eq_coeffs s valid i.val j.val i.isLt j.isLt hj
  let μ := ((Hex.GramSchmidt.Int.coeffs s.b).getRow i).get j
  have square : 4 * μ * μ ≤ 1 := reduced.1 i.val j.val hi i.isLt hj
  have μBound : |2 * μ| ≤ 1 := by
    have squared : (2 * μ) ^ 2 ≤ (1 : Rat)^2 := by nlinarith
    exact abs_le_of_sq_le_sq squared (by norm_num)
  have dnonneg : (0 : Rat) ≤ reductionDivisor s j := by positivity
  have scaled := mul_le_mul_of_nonneg_left μBound dnonneg
  have coeffEq : (((s.ν.getRow i).get j : Int) : Rat) = (reductionDivisor s j : Rat) * μ := coeff
  have bound : |2 * (((s.ν.getRow i).get j : Int) : Rat)| ≤ (reductionDivisor s j : Rat) := by
    rw [coeffEq, show (2 : Rat) * ((reductionDivisor s j : Rat) * μ) =
        (reductionDivisor s j : Rat) * (2*μ) by ring, abs_mul, abs_of_nonneg dnonneg]
    simpa only [mul_one] using scaled
  have intBound : |2 * (s.ν.getRow i).get j| ≤ (reductionDivisor s j : Int) := by
    exact_mod_cast bound
  have natBound : (2 * (s.ν.getRow i).get j).natAbs ≤ reductionDivisor s j := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs] using intBound :
      ((2 * (s.ν.getRow i).get j).natAbs : Int) ≤ (reductionDivisor s j : Int))
  simpa only [Int.natAbs_mul, show (2 : Int).natAbs = 2 by decide] using natBound

def scaleUp (cap : Nat) : Nat := (3*cap+1)/2

def scaleIter (cap : Nat) : Nat → Nat
  | 0 => cap
  | steps+1 => scaleUp (scaleIter cap steps)

theorem scaleUp_ge (cap : Nat) : cap ≤ scaleUp cap := by
  unfold scaleUp
  omega

theorem scaleIter_positive {cap : Nat} (positive : 0 < cap) (steps : Nat) :
    0 < scaleIter cap steps := by
  induction steps with
  | zero => exact positive
  | succ steps ih => exact ih.trans_le (scaleUp_ge _)

theorem scaleIter_comm (cap steps : Nat) :
    scaleIter (scaleUp cap) steps = scaleUp (scaleIter cap steps) := by
  induction steps with
  | zero => rfl
  | succ steps ih => rw [scaleIter,scaleIter,ih]

private theorem scaleUp_exact (b t : Nat) (positive : 0 < b) :
    scaleUp (2^b * 3^t) = 2^(b-1) * 3^(t+1) := by
  have even : (2 : Nat)^b = 2^(b-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel positive]
  unfold scaleUp
  rw [even,pow_succ]
  have rearrange : 3*(2^(b-1)*2*3^t)+1 = 2*(2^(b-1)*(3^t*3))+1 := by ring
  rw [rearrange]
  omega

theorem scaleIter_value (bits steps : Nat) (small : steps ≤ bits) :
    scaleIter (2^bits) steps = 2^(bits-steps) * 3^steps := by
  induction steps with
  | zero => simp [scaleIter]
  | succ steps ih =>
    rw [scaleIter,ih (by omega),scaleUp_exact (bits-steps) steps (by omega)]
    have equal : bits-steps-1 = bits-(steps+1) := by omega
    rw [equal]

def reductionGrowthBits (steps : Nat) : Nat := (3*steps+4)/5

theorem reductionGrowthBits_le {steps : Nat} (small : steps ≤ 7) :
    reductionGrowthBits steps ≤ steps := by
  interval_cases steps <;> decide

theorem scaleIter_bits (bits steps maxSteps : Nat) (stepsFit : steps ≤ maxSteps)
    (maxFit : maxSteps ≤ 7) (room : maxSteps ≤ bits) :
    scaleIter (2^bits) steps ≤ 2 ^ (bits + reductionGrowthBits maxSteps) := by
  have power : (3 : Nat)^steps ≤ 2^(steps+reductionGrowthBits steps) := by
    have small : steps ≤ 7 := stepsFit.trans maxFit
    interval_cases steps <;> decide
  have growth : reductionGrowthBits steps ≤ reductionGrowthBits maxSteps := by unfold reductionGrowthBits; omega
  rw [scaleIter_value bits steps (stepsFit.trans room)]
  refine (Nat.mul_le_mul_left _ power).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega


private theorem scaled_column {n m : Nat} (s : LLLState n m) (j k : Fin n)
    (hjk : j.val < k.val) (cap : Nat) (capPos : 0 < cap)
    (positive : 0 < reductionDivisor s j)
    (bounded : RowScaledBound s k cap) (earlier : EarlierRowsScaled s k) :
    RowScaledBound (s.sizeReduceColumn j k hjk) k (scaleUp cap) ∧
      EarlierRowsScaled (s.sizeReduceColumn j k hjk) k := by
  have dEq (l : Fin n) : reductionDivisor (s.sizeReduceColumn j k hjk) l = reductionDivisor s l := by
    unfold reductionDivisor
    rw [sizeReduceColumn_d_eq]
  by_cases reduce : columnReduces s j k
  · constructor
    · intro l hl
      rw [dEq, column_coefficients s j k hjk reduce k l, if_neg (by simp)]
      by_cases pivot : l = j
      · subst l
        rw [if_pos rfl]
        have residue := nearestQuotient_residue_le ((s.ν.getRow k).get j)
          (reductionDivisor s j) positive
        have coarse : (((s.ν.getRow k).get j) -
            nearestQuotient ((s.ν.getRow k).get j) (reductionDivisor s j) *
              (reductionDivisor s j : Int)).natAbs ≤ reductionDivisor s j := by omega
        exact coarse.trans (Nat.le_mul_of_pos_right _ (capPos.trans_le (scaleUp_ge cap)))
      · rw [if_neg pivot]
        split
        · rename_i before
          have q := nearestQuotient_scaled_bound ((s.ν.getRow k).get j) (reductionDivisor s j)
            cap positive (bounded j hjk)
          have source := earlier j hjk l before
          let coeff := ((s.ν.getRow j).get l).natAbs
          have magnitude := sub_mul_abs_le ((s.ν.getRow k).get l) (columnQuotient s j k)
            ((s.ν.getRow j).get l) (reductionDivisor s l * cap) cap
            coeff (bounded l hl) q le_rfl
          have update := Nat.mul_le_mul_left 2 magnitude
          have sourceProduct := Nat.mul_le_mul_left cap source
          change cap * (2 * coeff) ≤ _ at sourceProduct
          apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
          apply update.trans
          calc
            _ = 2 * (reductionDivisor s l * cap) + cap * (2 * coeff) := by ring
            _ ≤ 2 * (reductionDivisor s l * cap) + cap * reductionDivisor s l :=
              Nat.add_le_add_left sourceProduct _
            _ = reductionDivisor s l * (3 * cap) := by ring
            _ ≤ reductionDivisor s l * (2 * scaleUp cap) :=
              Nat.mul_le_mul_left _ (by unfold scaleUp; omega)
            _ = 2 * (reductionDivisor s l * scaleUp cap) := by ring
        · exact (bounded l hl).trans (Nat.mul_le_mul_left _ (scaleUp_ge cap))
    · intro i hi l hl
      have different : i ≠ k := fun equal => (Nat.ne_of_lt hi) (congrArg Fin.val equal)
      rw [dEq, column_coefficients s j k hjk reduce i l, if_pos different]
      exact earlier i hi l hl
  · rw [column_noop s j k hjk reduce]
    exact ⟨fun l hl => (bounded l hl).trans (Nat.mul_le_mul_left _ (scaleUp_ge cap)), earlier⟩

private theorem scaled_columns {n m : Nat} (k : Fin n) (visited : List (Fin k.val))
    (s : LLLState n m) (cap : Nat) (capPos : 0 < cap)
    (positive : ∀ j : Fin n, 0 < reductionDivisor s j)
    (bounded : RowScaledBound s k cap) (earlier : EarlierRowsScaled s k) :
    RowScaledBound (visited.foldl (reduceColumn k) s) k (scaleIter cap visited.length) := by
  induction visited generalizing s cap with
  | nil => simpa [scaleIter] using bounded
  | cons j tail ih =>
    let col : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have column := scaled_column s col k j.isLt cap capPos (positive col) bounded earlier
    have result := ih (reduceColumn k s j) (scaleUp cap) (capPos.trans_le (scaleUp_ge cap))
      (fun i => by
        change 0 < reductionDivisor (s.sizeReduceColumn col k j.isLt) i
        unfold reductionDivisor
        rw [sizeReduceColumn_d_eq]
        exact positive i) column.1 column.2
    simpa only [List.foldl_cons,List.length_cons,scaleIter_comm,scaleIter] using result

private theorem reductionDivisor_foldl {n m : Nat} (k : Fin n)
    (visited : List (Fin k.val)) (s : LLLState n m) (col : Fin n) :
    reductionDivisor (visited.foldl (reduceColumn k) s) col = reductionDivisor s col := by
  induction visited generalizing s with
  | nil => rfl
  | cons pivot tail ih =>
    rw [List.foldl_cons, ih]
    unfold reductionDivisor
    exact congrArg (fun d => d.get ⟨col.val + 1, Nat.succ_lt_succ col.isLt⟩)
      (sizeReduceColumn_d_eq s ⟨pivot.val, Nat.lt_trans pivot.isLt k.isLt⟩ k pivot.isLt)

private theorem prefix_gsoStep {n m : Nat} (b : Hex.Matrix Int n m) (k i : Nat)
    (reduced : prefixLLLReduced b k (77/96))
    (inside : i+1 < k) (nextInside : i+1 < n) :
    gsoNorm b ⟨i, by omega⟩ ≤ 2 * gsoNorm b ⟨i+1, nextInside⟩ := by
  let current : Fin n := ⟨i, by omega⟩
  let next : Fin n := ⟨i+1, nextInside⟩
  let μ := gsoCoeff b next current
  have lovasz := reduced.2 i inside nextInside
  change (77 / 96 : Rat) * gsoNorm b current ≤
    gsoNorm b next + μ * μ * gsoNorm b current at lovasz
  have size := reduced.1 (i+1) i inside nextInside (by omega)
  change 4 * μ * μ ≤ (1 : Rat) at size
  have square : μ * μ ≤ (1 / 4 : Rat) := by nlinarith
  have nonnegative := gsoNorm_nonneg b current
  have estimate := mul_le_mul_of_nonneg_right square nonnegative
  change gsoNorm b current ≤ 2 * gsoNorm b next
  linarith

private theorem reducedPrefix_gso_lower {n m : Nat} (s : LLLState n m) (k : Fin n)
    (valid : s.Valid) (independent : s.b.independent)
    (reduced : prefixLLLReduced s.b k.val (77/96))
    (j : Fin n) (inside : j.val < k.val) :
    (1 : Rat) / (2 ^ (k.val - 1) : Nat) ≤ gsoNorm s.b j := by
  have weighted (i : Nat) (hi : i < k.val) :
      (1 : Rat) ≤ (2 : Rat)^i * gsoNorm s.b ⟨i, Nat.lt_trans hi k.isLt⟩ := by
    induction i with
    | zero =>
      rw [pow_zero, one_mul, gsoNorm_stored_ratio s valid independent]
      have one : s.d.get ⟨0, by omega⟩ = 1 := by
        rw [valid.d_eq]
        exact GramSchmidt.Int.gramDet_zero s.b
      have next := stored_gram_positive s valid independent ⟨1, by omega⟩
      change (1 : Rat) ≤ (s.d.get ⟨1, by omega⟩ : Rat) / (s.d.get ⟨0, by omega⟩ : Rat)
      rw [one]
      simp only [Nat.cast_one, div_one]
      exact_mod_cast next
    | succ i ih =>
      have nextInside : i+1 < n := Nat.lt_trans hi k.isLt
      have earlier := ih (by omega)
      have step := prefix_gsoStep s.b k.val i reduced hi nextInside
      calc
        _ ≤ (2 : Rat)^i * gsoNorm s.b ⟨i, by omega⟩ := earlier
        _ ≤ (2 : Rat)^i * (2 * gsoNorm s.b ⟨i+1, nextInside⟩) :=
          mul_le_mul_of_nonneg_left step (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have h := weighted j.val inside
  have powBound : (2 : Rat)^j.val ≤ 2 ^ (k.val-1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  apply (div_le_iff₀ (by positivity : (0 : Rat) < 2 ^ (k.val-1))).mpr
  have cap := mul_le_mul_of_nonneg_right powBound (gsoNorm_nonneg s.b j)
  exact h.trans (by simpa only [mul_comm] using cap)

def reductionInitialBits (k : Nat) : Nat := (37 + (k - 1) + 1) / 2
def reductionPrefixBits (rank index : Nat) : Nat :=
  reductionInitialBits rank + reductionGrowthBits (rank - index)
def reductionCoefficientBits (rank index : Nat) : Nat :=
  35 * index + reductionPrefixBits rank index

private theorem initial_scaled_bound {n m : Nat} (s : LLLState n m) (k : Fin n)
    (valid : s.Valid) (independent : s.b.independent)
    (lower : ∀ j : Fin n, j.val < k.val →
      (1 : Rat) / (2 ^ (k.val - 1) : Nat) ≤ gsoNorm s.b j)
    (normBound : (s.b.row k).normSq ≤ 2 ^ 37) :
    RowScaledBound s k (2 ^ reductionInitialBits k.val) := by
  intro j hj
  let d : Nat := 2 ^ (k.val - 1)
  have Dpositive : (0 : Rat) < (d : Rat) := by dsimp [d]; positivity
  have unit : (1 : Rat) ≤ (d : Rat) * gsoNorm s.b j := by
    have h := (div_le_iff₀ Dpositive).mp (lower j hj)
    simpa only [mul_comm] using h
  have rowBound : (((s.b.row k).normSq : Int) : Rat) ≤ 2 ^ 37 := by exact_mod_cast normBound
  have term := (gso_term_le_row_norm s.b k j).trans rowBound
  have square : gsoCoeff s.b k j ^ 2 ≤ (d : Rat) * (2 ^ 37 : Rat) := by
    calc
      _ ≤ gsoCoeff s.b k j ^ 2 * ((d : Rat) * gsoNorm s.b j) := by
        nth_rw 1 [← mul_one (gsoCoeff s.b k j ^ 2)]
        exact mul_le_mul_of_nonneg_left unit (sq_nonneg _)
      _ = (d : Rat) * (gsoCoeff s.b k j ^ 2 * gsoNorm s.b j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left term Dpositive.le
  have square' : gsoCoeff s.b k j ^ 2 ≤ (2 ^ reductionInitialBits k.val : Rat) ^ 2 := by
    refine square.trans ?_
    dsimp [d]
    push_cast
    rw [← pow_add, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    unfold reductionInitialBits
    omega
  have absCoeff := abs_le_of_sq_le_sq square' (by positivity)
  have eq := HexLLLTheory.lllState_ν_eq_coeffs s valid k.val j.val k.isLt j.isLt hj
  change (((s.ν.getRow k).get j : Int) : Rat) = (reductionDivisor s j : Rat) * gsoCoeff s.b k j at eq
  have dnonneg : (0 : Rat) ≤ reductionDivisor s j := by positivity
  have bound : |(((s.ν.getRow k).get j : Int) : Rat)| ≤ (reductionDivisor s j : Rat) * 2 ^ reductionInitialBits k.val := by
    rw [eq, abs_mul, abs_of_nonneg dnonneg]
    exact mul_le_mul_of_nonneg_left absCoeff dnonneg
  have intBound : |(s.ν.getRow k).get j| ≤ (reductionDivisor s j : Int) * 2 ^ reductionInitialBits k.val := by
    exact_mod_cast bound
  exact_mod_cast (by simpa only [Int.natCast_natAbs] using intBound :
    ((s.ν.getRow k).get j).natAbs ≤ (reductionDivisor s j : Int) * 2 ^ reductionInitialBits k.val)

theorem native_reduction_scaled_bounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n)
    (index : k.val = (nativeOuter basis hn fuel).index)
    (visited : List (Fin k.val)) (maxVisited : Nat) (length : visited.length ≤ maxVisited) (maxSmall : maxVisited ≤ 7) (j : Fin k.val) :
    let state := visited.foldl (reduceColumn k) (nativeOuter basis hn fuel).state
    let col : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    ((state.ν.getRow k).get col).natAbs ≤ 2 ^ (35*(j.val+1) + (reductionInitialBits k.val + reductionGrowthBits maxVisited)) ∧
      (columnQuotient state col k).natAbs ≤ 2 ^ (reductionInitialBits k.val + reductionGrowthBits maxVisited) ∧
      reductionDivisor state col ≤ 2 ^ (35 * (j.val+1)) := by
  let outer := nativeOuter basis hn fuel
  let col : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  have good := nativeOuter_good basis hn independent fuel
  have determinants := nativeOuter_gramDet_bound basis hn nle fits independent fuel
  have norms := nativeOuter_smallNorms basis hn nle fits independent fuel
  have pre := nativeOuter_prefixReduced basis hn independent fuel
  rw [← index] at pre
  have earlier := earlierRowsScaled_of_prefix outer.state k good.1 pre
  have active := initial_scaled_bound outer.state k good.1 good.2
    (reducedPrefix_gso_lower outer.state k good.1 good.2 pre) (norms k)
  have bound := scaled_columns k visited outer.state (2 ^ reductionInitialBits k.val) (by positivity)
    (fun l => stored_gram_positive _ good.1 good.2 ⟨l.val + 1, Nat.succ_lt_succ l.isLt⟩)
    active earlier col j.isLt
  let state := visited.foldl (reduceColumn k) outer.state
  have size : maxVisited ≤ reductionInitialBits k.val := by unfold reductionInitialBits; omega
  have cap := scaleIter_bits (reductionInitialBits k.val) visited.length maxVisited length maxSmall size
  have normalized := bound.trans (Nat.mul_le_mul_left (reductionDivisor state col) cap)
  have dBound : reductionDivisor state col ≤ 2 ^ (35 * (j.val+1)) := by
    rw [reductionDivisor_foldl k visited outer.state col]
    exact determinants ⟨j.val + 1, Nat.succ_lt_succ col.isLt⟩
  have dPositive : 0 < reductionDivisor state col := by
    rw [reductionDivisor_foldl k visited outer.state col]
    exact stored_gram_positive _ good.1 good.2 _
  have qBound := nearestQuotient_scaled_bound ((state.ν.getRow k).get col)
    (reductionDivisor state col) (2 ^ (reductionInitialBits k.val + reductionGrowthBits maxVisited)) dPositive normalized
  exact ⟨normalized.trans ((Nat.mul_le_mul_right _ dBound).trans_eq (by simp only [pow_add])),
    qBound, dBound⟩

/-- Earlier rows are unchanged by every partial sweep of the active row. -/
private theorem reduction_basis_other {n m : Nat} (k : Fin n)
    (visited : List (Fin k.val)) (s : LLLState n m) (i : Fin n) (other : i ≠ k) (c : Fin m) :
    (((visited.foldl (reduceColumn k) s).b.getRow i).get c) = (s.b.getRow i).get c := by
  induction visited generalizing s with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    let col : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    change (((s.sizeReduceColumn col k j.isLt).b.getRow i).get c) = _
    by_cases reducing : columnReduces s col k
    · rw [column_basis s col k j.isLt reducing i c, if_neg other]
    · rw [column_noop s col k j.isLt reducing]

private theorem reduction_coeff_other {n m : Nat} (k : Fin n)
    (visited : List (Fin k.val)) (s : LLLState n m) (i : Fin n) (other : i ≠ k) (c : Fin n) :
    (((visited.foldl (reduceColumn k) s).ν.getRow i).get c) = (s.ν.getRow i).get c := by
  induction visited generalizing s with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    let col : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    change (((s.sizeReduceColumn col k j.isLt).ν.getRow i).get c) = _
    by_cases reducing : columnReduces s col k
    · rw [column_coefficients s col k j.isLt reducing i c, if_pos other]
    · rw [column_noop s col k j.isLt reducing]

theorem native_reduction_tight_rows {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n)
    (index : k.val = (nativeOuter basis hn fuel).index)
    (visited : List (Fin k.val)) (length : visited.length < k.val) (j : Fin k.val) :
    let s := visited.foldl (reduceColumn k) (nativeOuter basis hn fuel).state
    let row : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    (∀ c, ((s.b.getRow row).get c).natAbs ≤ 2^19) ∧
    (∀ c, ((s.b.getRow k).get c).natAbs ≤ 2^52) ∧
    (∀ c : Fin n, c.val < j.val → ((s.ν.getRow row).get c).natAbs ≤ 2^(35*c.val+34)) ∧
    (∀ c : Fin n, c.val < j.val → ((s.ν.getRow k).get c).natAbs ≤ 2^(35*c.val+61)) := by
  let initial := (nativeOuter basis hn fuel).state
  have initialCoordinate (r c : Fin n) : ((initial.b.getRow r).get c).natAbs ≤ 2^19 := by
    apply natAbs_le_pow_of_sq_le _ 37 19 (by decide)
    exact (coordinate_sq_le_norm initial.b r c).trans
      (nativeOuter_smallNorms basis hn nle fits independent fuel r)
  have active (columns : List (Fin k.val)) (small : columns.length ≤ k.val) (c : Fin n) :
      (((columns.foldl (reduceColumn k) initial).b.getRow k).get c).natAbs ≤
        2^19 + columns.length * 2^48 := by
    induction columns using List.reverseRecOn with
    | nil => simpa using initialCoordinate k c
    | append_singleton columns pivot ih =>
      have prefixSmall : columns.length < k.val := by simpa using small
      have previous := ih (by omega)
      have qSmall := (native_reduction_scaled_bounds hn nle basis fits independent fuel k index columns
        (k.val-1) (by omega) (by have := k.isLt; omega) pivot).2.1
      have q := qSmall.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show reductionInitialBits k.val + reductionGrowthBits (k.val-1) ≤ 29 by
          have rank := k.isLt
          have steps := reductionGrowthBits_le (steps := k.val-1) (by omega)
          unfold reductionInitialBits
          omega))
      let col : Fin n := ⟨pivot.val, Nat.lt_trans pivot.isLt k.isLt⟩
      let s := columns.foldl (reduceColumn k) initial
      have other : col ≠ k := by
        intro equal
        have h := congrArg Fin.val equal
        exact (Nat.ne_of_lt pivot.isLt) h
      have smallSource : ((s.b.getRow col).get c).natAbs ≤ 2^19 := by
        rw [reduction_basis_other k columns initial col other c]
        exact initialCoordinate col c
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      change (((s.sizeReduceColumn col k pivot.isLt).b.getRow k).get c).natAbs ≤
        2^19 + (columns.length + 1) * 2^48
      by_cases reducing : columnReduces s col k
      · rw [column_basis s col k pivot.isLt reducing k c, if_pos rfl]
        have amount := sub_mul_abs_le ((s.b.getRow k).get c) (columnQuotient s col k)
          ((s.b.getRow col).get c) (2^19 + columns.length * 2^48) (2^29) (2^19)
          previous q smallSource
        refine amount.trans_eq ?_
        have power : (2 : Nat)^29 * 2^19 = 2^48 := by decide
        simp only [power, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · rw [column_noop s col k pivot.isLt reducing]
        exact previous.trans (by rw [Nat.add_mul, Nat.one_mul]; omega)
  let row : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  have other : row ≠ k := by
    intro equal
    exact (Nat.ne_of_lt j.isLt) (congrArg Fin.val equal)
  have reduced := nativeOuter_prefixReduced basis hn independent fuel
  rw [← index] at reduced
  have earlier := earlierRowsScaled_of_prefix initial k
    (nativeOuter_good basis hn independent fuel).1 reduced
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [reduction_basis_other k visited initial row other c]
    exact initialCoordinate row c
  · intro c
    have h := active visited length.le c
    have few : visited.length ≤ 7 := by have := k.isLt; omega
    exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right (2^48) few) (2^19)).trans
      (by decide : 2^19 + 7 * 2^48 ≤ 2^52))
  · intro c before
    rw [reduction_coeff_other k visited initial row other c]
    have h := earlier row j.isLt c before
    have d := nativeOuter_gramDet_bound basis hn nle fits independent fuel
      ⟨c.val+1, Nat.succ_lt_succ c.isLt⟩
    change reductionDivisor initial c ≤ 2 ^ (35*(c.val+1)) at d
    have power : 2 ^ (35*(c.val+1)) = 2 * 2 ^ (35*c.val+34) := by
      rw [show 35*(c.val+1) = (35*c.val+34)+1 by omega, Nat.pow_succ]
      ring
    omega
  · intro c before
    let cj : Fin k.val := ⟨c.val, Nat.lt_trans before j.isLt⟩
    have h := (native_reduction_scaled_bounds hn nle basis fits independent fuel k index visited (k.val-1) (by omega) (by have := k.isLt; omega) cj).1
    apply h.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold reductionInitialBits
    have := j.isLt
    have := k.isLt
    have growth := reductionGrowthBits_le (steps := k.val-1) (by omega)
    change 35*cj.val + 35 + ((37 + (k.val - 1) + 1) / 2 + reductionGrowthBits (k.val-1)) ≤ 35*c.val+61
    have close : cj.val = c.val := rfl
    have growth6 : reductionGrowthBits (k.val-1) ≤ 4 := by
      unfold reductionGrowthBits
      omega
    omega


/-- Bounds for the two rows exchanged by a swap at index `k`: every basis
coordinate of the size-reduced state has at most 19 magnitude bits, and the
coefficient prefixes of rows `k-1` and `k` before column `k-1` fit in 210 bits. -/
theorem native_swap_row_bounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (k : Fin n)
    (index : k.val = (nativeOuter basis hn fuel).index) :
    (∀ r c : Fin n,
      ((((nativeOuter basis hn fuel).state.sizeReduce k.val).b.getRow r).get c).natAbs ≤ 2^19) ∧
    (∀ r : Fin n, r.val ≤ k.val → ∀ c : Fin n, c.val < r.val → c.val + 1 < k.val →
      ((((nativeOuter basis hn fuel).state.sizeReduce k.val).ν.getRow r).get c).natAbs ≤ 2^210) := by
  let s := (nativeOuter basis hn fuel).state
  have good := nativeOuter_good basis hn independent fuel
  constructor
  · intro r c
    apply natAbs_le_pow_of_sq_le _ 37 19 (by decide)
    exact (coordinate_sq_le_norm _ r c).trans
      (nativeOuter_sizeReduce_smallNorms basis hn nle fits independent fuel k.val r)
  · intro r hr c hcr hck
    have d := nativeOuter_gramDet_bound basis hn nle fits independent fuel
      ⟨c.val+1, Nat.succ_lt_succ c.isLt⟩
    have hs : 35*(c.val+1) ≤ 210 := by have := k.isLt; omega
    have cap : s.d.get ⟨c.val+1, Nat.succ_lt_succ c.isLt⟩ ≤ 2^210 :=
      d.trans (Nat.pow_le_pow_right (by decide) hs)
    have twice : 2 * (((s.sizeReduce k.val).ν.getRow r).get c).natAbs ≤
        s.d.get ⟨c.val+1, Nat.succ_lt_succ c.isLt⟩ := by
      by_cases equal : r.val = k.val
      · have rk : r = k := Fin.ext equal
        rw [rk]
        have h := sizeReduce_ν_bound s k.val k.isLt good.1 good.2 c.val (by omega)
        simpa using h
      · have prefixR := nativeOuter_prefixReduced basis hn independent fuel
        rw [← index] at prefixR
        have red := sizeReduce_prefixLLLReduced s k.val (77/96) prefixR
        have v := LLLState.sizeReduce_valid s k.val good.1
        have e := earlierRowsScaled_of_prefix (s.sizeReduce k.val) k v red r (by omega) c hcr
        unfold reductionDivisor at e
        rw [LLLState.sizeReduce_d] at e
        exact e
    change (((s.sizeReduce k.val).ν.getRow r).get c).natAbs ≤ 2^210
    omega

end HermiteSVP.RiscvCandidate
