import RiscvCandidate.LLLInputBounds
import RiscvCandidate.IndexReduced

/-!
The bounded exact-integer algorithm implemented by the candidate image.
It is integer LLL whose Lovász test at index `k` uses δ_k = p_k/96 with
p = 89, 82, 76, 72, 72, 72, 44. For every permitted input, 28,008 outer
iterations reach the final index. The final basis is size reduced and each
adjacent pair `(k-1, k)` satisfies its own Lovász condition, so
(p_k - 24)·‖b*_(k-1)‖² ≤ 96·‖b*_k‖². Multiplying these per-index growth bounds
gives the challenge's length bound in every dimension through eight.

These theorems concern the integer algorithm. The concrete instruction stream
still needs a refinement proof before it is a RISC-V certificate.
-/

namespace HermiteSVP.RiscvCandidate

open Hex Hex.Internal

-- Match the algebra instances used by the determinant transport lemmas.
local instance baselineGrindCommRing : Lean.Grind.CommRing Int := CommRing.toGrindCommRing Int
local instance baselineGrindRing : Lean.Grind.Ring Int := (CommRing.toGrindCommRing Int).toRing

def baselineIterations : Nat := 28008

def boundedBasis {n : Nat} (basis : Basis n) (hn : 0 < n) : Hex.Matrix Int n n :=
  (loopWithin nativeNext baselineIterations
    (⟨LLLState.ofBasis (hexBasis basis), 1, by omega, hn⟩ : NativePosition n n)).state.b

def boundedVector {n : Nat} (basis : Basis n) (hn : 0 < n) : Vector n :=
  fromHexVector ((boundedBasis basis hn).row ⟨0, hn⟩)

/-- Product of the per-index growth factors `p_j - 24` for `1 ≤ j ≤ k`. -/
def growthFactor : Nat → Nat
  | 0 => 1
  | k + 1 => growthFactor k * (lovaszNumerator (k + 1) - 24)

def hermiteWeight (n : Nat) : Nat := ∏ k ∈ Finset.range n, growthFactor k

theorem index_gram_growth (n : Nat) (g : Nat → Rat)
    (hstep : ∀ k : Nat, k + 1 < n →
      ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * g k ≤ 96 * g (k + 1)) :
    ∀ k : Nat, k < n → (growthFactor k : Rat) * g 0 ≤ (96 : Rat) ^ k * g k := by
  intro k
  induction k with
  | zero => simp [growthFactor]
  | succ k ih =>
    intro hk
    have hi := ih (by omega)
    have hs := hstep k hk
    have c : (0 : Rat) ≤ ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) := by positivity
    calc
      (growthFactor (k + 1) : Rat) * g 0 =
          ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * ((growthFactor k : Rat) * g 0) := by
        simp only [growthFactor, Nat.cast_mul]; ring
      _ ≤ ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * (96 ^ k * g k) :=
        mul_le_mul_of_nonneg_left hi c
      _ = 96 ^ k * (((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * g k) := by ring
      _ ≤ 96 ^ k * (96 * g (k + 1)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 96 ^ (k + 1) * g (k + 1) := by ring

theorem index_gram_product_bound (n : Nat) (g : Nat → Rat) (hg : 0 ≤ g 0)
    (hstep : ∀ k : Nat, k + 1 < n →
      ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * g k ≤ 96 * g (k + 1)) :
    (hermiteWeight n : Rat) * (g 0) ^ n ≤
      (96 : Rat) ^ hermiteExponent n * ∏ i : Fin n, g i.val := by
  have hsum : (∑ i : Fin n, i.val) = hermiteExponent n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    rfl
  have hp := Finset.prod_le_prod
    (s := Finset.univ)
    (f := fun i : Fin n => (growthFactor i.val : Rat) * g 0)
    (g := fun i : Fin n => (96 : Rat) ^ i.val * g i.val)
    (fun i _ => by positivity)
    (fun i _ => index_gram_growth n g hstep i.val i.isLt)
  have weight : (hermiteWeight n : Rat) = ∏ i : Fin n, (growthFactor i.val : Rat) := by
    rw [hermiteWeight, Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => (growthFactor i : Rat))]
  rw [weight]
  simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsum] using hp

theorem index_hermite_factor (n : Nat) (hn : 0 < n) (hmax : n ≤ 8) :
    (96 : Int) ^ hermiteExponent n ≤ (hermiteWeight n : Int) * (n : Int) ^ n := by
  interval_cases n <;> decide

theorem growthFactor_pos (k : Nat) : 0 < growthFactor k := by
  induction k with
  | zero => simp [growthFactor]
  | succ k ih =>
    simp only [growthFactor]
    have := lovaszNumerator_gt (k + 1)
    exact Nat.mul_pos ih (by omega)

theorem hermiteWeight_pos (n : Nat) : 0 < hermiteWeight n := by
  unfold hermiteWeight
  exact Finset.prod_pos (fun k _ => growthFactor_pos k)

theorem gramNorm_index_step {n : Nat} (b : Hex.Matrix Int n n) (hred : IndexReduced b n) :
    ∀ k : Nat, k + 1 < n →
      ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * gramNorm b k ≤ 96 * gramNorm b (k + 1) := by
  intro k hk
  have lov := (hred (k + 1)).2 k (by omega) hk
  have size := (hred n).1 (k + 1) k (by omega) hk (by omega)
  simp only [gramNorm, dif_pos hk, dif_pos (show k < n by omega)]
  let iFin : Fin n := ⟨k, by omega⟩
  let ip1Fin : Fin n := ⟨k + 1, hk⟩
  let N := LLLCore.basisNormSq (GramSchmidt.Int.basis b) iFin
  let N' := LLLCore.basisNormSq (GramSchmidt.Int.basis b) ip1Fin
  let μ := (GramSchmidt.Int.coeffs b)[ip1Fin][iFin]
  change lovaszDelta (k + 1) * N ≤ N' + μ * μ * N at lov
  change 4 * μ * μ ≤ 1 at size
  change ((lovaszNumerator (k + 1) - 24 : Nat) : Rat) * N ≤ 96 * N'
  have nonneg : 0 ≤ N := LLLCore.basisNormSq_nonneg _ _
  have gt := lovaszNumerator_gt (k + 1)
  rw [Nat.cast_sub (by omega)]
  unfold lovaszDelta at lov
  have part : μ * μ * N ≤ N / 4 := by nlinarith
  push_cast
  linarith

theorem nativeLoop_det_sq {n : Nat} (position : NativePosition n n) (fuel : Nat) :
    Hex.Matrix.det (loopWithin nativeNext fuel position).state.b ^ 2 =
      Hex.Matrix.det position.state.b ^ 2 := by
  induction fuel generalizing position with
  | zero => rfl
  | succ fuel ih =>
    rcases position with ⟨s, k, hk, hkn⟩
    cases step : nativeNext ⟨s, k, hk, hkn⟩ with
    | none => simp only [loopWithin, step]
    | some next =>
      simp only [loopWithin, step]
      rw [ih next]
      by_cases done : k = n
      · simp [nativeNext, done] at step
      · simp only [nativeNext, done, ↓reduceDIte] at step
        split at step
        · cases Option.some.inj step
          change Hex.Matrix.det (s.sizeReduce k).b ^ 2 = _
          rw [sizeReduce_det]
        · cases Option.some.inj step
          change Hex.Matrix.det ((s.sizeReduce k).swapStep k).b ^ 2 = _
          rw [swapStep_det_sq, sizeReduce_det]

theorem nativeNext_none_index {n m : Nat} (position : NativePosition n m)
    (done : nativeNext position = none) : position.index = n := by
  unfold nativeNext at done
  dsimp only at done
  split_ifs at done with h
  exact h

theorem boundedBasis_done {n : Nat} (basis : Basis n) (input : RiscvInput basis) :
    (loopWithin nativeNext baselineIterations
      (⟨LLLState.ofBasis (hexBasis basis), 1, by omega, input.1⟩ : NativePosition n n)).index = n := by
  let position : NativePosition n n := ⟨LLLState.ofBasis (hexBasis basis), 1, by omega, input.1⟩
  have good : position.Good :=
    ⟨HexLLLTheory.LLLState.ofBasis_valid _, hexBasis_independent basis input.2.2.1⟩
  have potential := hexBasis_initial_potential_bound input.2.1 basis input.2.2.2
  have done := nativeProgressRules.log_fuel_finishes 1400 position good potential
  have stable := nativeProgressRules.log_fuel_stable 1400 position good potential (8 - n)
  have full : 20 * 1400 + n + (8 - n) = baselineIterations := by
    have h8 : n ≤ 8 := input.2.1
    unfold baselineIterations; omega
  rw [full] at stable
  apply nativeNext_none_index
  change nativeNext (loopWithin nativeNext baselineIterations position) = none
  rw [stable]
  exact done

theorem boundedVector_shortVector {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) : ShortVector basis (boundedVector basis input.1) := by
  have hn := input.1
  have hmax : n ≤ 8 := input.2.1
  have hb := input.2.2.1
  let position : NativePosition n n := ⟨LLLState.ofBasis (hexBasis basis), 1, by omega, hn⟩
  have good : position.Good :=
    ⟨HexLLLTheory.LLLState.ofBasis_valid _, hexBasis_independent basis hb⟩
  have finalGood := nativeProgressRules.preserves baselineIterations position good
  have hind : (boundedBasis basis hn).independent := finalGood.2
  have reduced := nativeLoop_indexReduced position good (indexReduced_one _) baselineIterations
  rw [boundedBasis_done basis input] at reduced
  have hdet := nativeLoop_det_sq position baselineIterations
  change Hex.Matrix.det (boundedBasis basis hn) ^ 2 = Hex.Matrix.det (hexBasis basis) ^ 2 at hdet
  rw [hexBasis_det] at hdet
  have weighted : (hermiteWeight n : Int) * squaredNorm (boundedVector basis hn) ^ n ≤
      (96 : Int) ^ hermiteExponent n * basis.det ^ 2 := by
    have hp := index_gram_product_bound n (gramNorm (boundedBasis basis hn))
      (by rw [gramNorm_first _ hn]; exact_mod_cast
        (Finset.sum_nonneg fun _ _ => sq_nonneg _ : (0 : Int) ≤ _))
      (gramNorm_index_step _ reduced)
    rw [gramNorm_first _ hn, gramNorm_prod _ hind] at hp
    have hdetR : ((Hex.Matrix.det (boundedBasis basis hn) : Int) : Rat) ^ 2 =
        ((basis.det : Int) : Rat) ^ 2 := by exact_mod_cast hdet
    rw [hdetR] at hp
    exact_mod_cast hp
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hp := firstVector_norm_pos (boundedBasis basis hn) hn hind
    change 0 < squaredNorm (boundedVector basis hn) at hp
    rw [hz] at hp
    simpa [squaredNorm] using hp
  · apply inLattice_fromHexVector basis
    apply (nativeLoop_memLattice_iff position baselineIterations _).mp
    exact Hex.Matrix.row_memLattice (boundedBasis basis hn) ⟨0, hn⟩
  · have factor := index_hermite_factor n hn hmax
    have weightPos : (0 : Int) < hermiteWeight n := by exact_mod_cast hermiteWeight_pos n
    have hnonneg : 0 ≤ basis.det ^ 2 := sq_nonneg _
    have bound : (hermiteWeight n : Int) * squaredNorm (boundedVector basis hn) ^ n ≤
        (hermiteWeight n : Int) * ((n : Int) ^ n * basis.det ^ 2) := by
      calc
        _ ≤ (96 : Int) ^ hermiteExponent n * basis.det ^ 2 := weighted
        _ ≤ ((hermiteWeight n : Int) * (n : Int) ^ n) * basis.det ^ 2 :=
          mul_le_mul_of_nonneg_right factor hnonneg
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ weightPos).mp bound

theorem boundedVector_coordinate_bound {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) (i : Fin n) :
    |boundedVector basis input.1 i| ≤ 2 ^ 24 :=
  finite_output_bound input.1 input.2.1 basis input.2.2.2
    (boundedVector basis input.1) (boundedVector_shortVector basis input).2.2 i

/-- The ambient coordinates have an exact signed 64-bit representation. -/
theorem boundedVector_signed_word {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) (i : Fin n) :
    (BitVec.ofInt 64 (boundedVector basis input.1 i)).toInt =
      boundedVector basis input.1 i := by
  have bound := boundedVector_coordinate_bound basis input i
  have lower := (abs_le.mp bound).1
  have upper := (abs_le.mp bound).2
  apply BitVec.toInt_ofInt_eq_self
  all_goals norm_num at * <;> omega

end HermiteSVP.RiscvCandidate
