import Submission.Hermite

/-! Determinant-relative correctness of the actual exact integer LLL reducer
at larger dimension cutoffs. These are mathematical algorithm guarantees;
no machine execution, finite-word storage, or RISC-V cycle bound is asserted. -/
namespace HermiteSVP.Lll.TargetHermite
open scoped BigOperators
open Hex.Internal
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Full Gram determinant is preserved by each actual native size-reduction phase. -/
theorem phase_fullDet {n m : Nat} (s : LLLState n m) (k : Nat) (valid : s.Valid) :
    Hex.GramSchmidt.Int.gramDet (s.sizeReduce k).b n le_rfl=
      Hex.GramSchmidt.Int.gramDet s.b n le_rfl := by
  have after := (LLLState.sizeReduce_valid s k valid).d_eq n (by omega)
  rw [LLLState.sizeReduce_d] at after
  exact after.symm.trans (valid.d_eq n (by omega))

/-- Swapping adjacent rows changes no full Gram determinant, in any dimension. -/
theorem swap_fullDet {n m : Nat} (s : LLLState n m) (k : Nat) :
    Hex.GramSchmidt.Int.gramDet (s.swapStep k).b n le_rfl=
      Hex.GramSchmidt.Int.gramDet s.b n le_rfl := by
  unfold LLLState.swapStep
  split
  · rename_i inside
    split
    · rename_i positive
      exact Hex.GramSchmidt.Int.gramDet_adjacentSwap_of_ne s.b ⟨k,inside⟩ positive
        n le_rfl (by omega)
    · rfl
  · rfl

/-- Every fuel prefix of the pinned native LLL loop preserves the full Gram determinant. -/
theorem loop_fullDet {n m : Nat} (fuel : Nat) (s : LLLState n m) (k : Nat)
    (δ : Rat) (deltaLow : 1/4<δ) (deltaHigh : δ≤1) (positive : 1≤k) (inside : k≤n)
    (valid : s.Valid) (independent : s.b.independent) :
    Hex.GramSchmidt.Int.gramDet (lllLoop s k δ deltaLow deltaHigh positive inside fuel) n le_rfl=
      Hex.GramSchmidt.Int.gramDet s.b n le_rfl := by
  induction fuel generalizing s k with
  | zero => rfl
  | succ fuel ih =>
    rw [lllLoop]
    by_cases done : k=n
    · rw [dite_eq_left done]
    · rw [dite_eq_right done]
      have phaseValid := LLLState.sizeReduce_valid s k valid
      have phaseIndependent := LLLState.sizeReduce_independent s k independent valid phaseValid
      dsimp only
      split
      · exact (ih _ _ _ _ phaseValid phaseIndependent).trans (phase_fullDet s k valid)
      · have swapValid := LLLState.swapStep_valid (s.sizeReduce k) k phaseIndependent phaseValid
        have swapIndependent := LLLState.swapStep_independent (s.sizeReduce k) k
          phaseIndependent phaseValid (by omega) (by omega)
        exact (ih _ _ _ _ swapValid swapIndependent).trans
          ((swap_fullDet _ k).trans (phase_fullDet s k valid))

/-- Native LLL preserves the full Gram determinant without any precision or dimension restriction. -/
theorem reduce_fullDet {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1≤n)
    (independent : basis.independent) :
    Hex.GramSchmidt.Int.gramDet (Core.reduce basis positive) n le_rfl=
      Hex.GramSchmidt.Int.gramDet basis n le_rfl := by
  exact loop_fullDet (lllFuel (Core.initial basis)) (Core.initial basis) 1 Core.delta
    (by norm_num [Core.delta]) (by norm_num [Core.delta]) (by omega) positive
    (Core.initial_valid basis) independent

private theorem twice_fin_sum (n : Nat) :
    2*(∑ j : Fin n,j.val)+n=n*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith

/-- A convenient integral bound on the classical LLL Hermite multiplier. -/
theorem first_power_gamma {n m : Nat} (t : Nat) (cutoff : n≤4*t)
    (basis : Hex.Matrix Int n m) (positive : 0<n) (independent : basis.independent)
    (reduced : Hex.isLLLReduced basis (3/4) (1/2)) :
    (LLLGeometry.rowNorm basis ⟨0,positive⟩ : Rat)^n ≤
      ((2 : Rat)^t)^(2*n)*(Hex.GramSchmidt.Int.gramDet basis n le_rfl : Rat) := by
  have exponent : (∑ j : Fin n,j.val)≤t*(2*n) := by
    have sum := twice_fin_sum n
    have bound := Nat.mul_le_mul_right n cutoff
    nlinarith
  have factor : (∏ j : Fin n,(2 : Rat)^j.val)≤((2 : Rat)^t)^(2*n) := by
    rw [Finset.prod_pow_eq_pow_sum,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) exponent
  exact (LLLHermite.first_power_le_gram basis positive independent reduced).trans
    (mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg _))

/-- Taking roots turns a powered determinant inequality into the challenge metric. -/
theorem length_of_power {n : Nat} (positive : 0<n) (gamma : Nat) (basis : Basis n) (v : Vector n)
    (bound : (squaredNorm v : Real)^n≤(gamma : Real)^(2*n)*(basis.det : Real)^2) :
    HermiteLengthBound gamma 1 basis v := by
  have nonnegative : 0≤(squaredNorm v : Real) := by
    exact_mod_cast Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => sq_nonneg (v i))
  have detNonnegative : 0≤(|basis.det| : Real) := by positivity
  have leftPower : (Real.sqrt (squaredNorm v : Real))^(2*n)=(squaredNorm v : Real)^n := by
    rw [pow_mul,Real.sq_sqrt nonnegative]
  have rightPower : ((|basis.det| : Real)^((n : Real)⁻¹))^(2*n)=(basis.det : Real)^2 := by
    rw [Nat.mul_comm 2 n,pow_mul,Real.rpow_inv_natCast_pow detNonnegative (Nat.ne_of_gt positive)]
    simp only [sq_abs]
  unfold HermiteLengthBound
  norm_num only [Nat.cast_one,div_one]
  apply le_of_pow_le_pow_left₀ (n := 2*n) (by omega) (by positivity)
  rw [mul_pow,leftPower,rightPower]
  exact bound

/-- Any lattice-preserving classical LLL basis in dimension at most4t meets gamma2^t. -/
theorem first_short {n : Nat} (t : Nat) (cutoff : n≤4*t) (basis : Basis n)
    (b : Hex.Matrix Int n n) (positive : 0<n) (independent : b.independent)
    (reduced : Hex.isLLLReduced b (3/4) (1/2))
    (fullDet : Hex.GramSchmidt.Int.gramDet b n le_rfl=
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) n le_rfl)
    (lattice : ∀ v, Hex.Matrix.memLattice b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) :
    HermiteShortVector (2^t) 1 basis (fun i => (b.row ⟨0,positive⟩)[i]) := by
  refine ⟨LLLHermite.first_nonzero b positive independent,?_,?_⟩
  · apply LLLInputBasis.memLattice_to_input basis
    exact (lattice _).mp (Hex.Matrix.row_memLattice b ⟨0,positive⟩)
  · apply length_of_power positive (2^t) basis _
    have powered := first_power_gamma t cutoff b positive independent reduced
    have realPower : (LLLGeometry.rowNorm b ⟨0,positive⟩ : Real)^n≤
        ((2 : Real)^t)^(2*n)*(Hex.GramSchmidt.Int.gramDet b n le_rfl : Real) := by
      have transported := (Rat.cast_le (K := Real)).mpr powered
      simpa only [Rat.cast_pow,Rat.cast_intCast,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using transported
    have determinant : (Hex.GramSchmidt.Int.gramDet b n le_rfl : Real)=(basis.det : Real)^2 := by
      rw [fullDet]
      exact_mod_cast LLLInputBasis.fromBasis_gramDet basis
    rw [determinant] at realPower
    simpa only [Nat.cast_pow,Nat.cast_ofNat,LLLGeometry.rowNorm,squaredNorm] using realPower

/-- First vector of the actual total exact native LLL computation. -/
def nativeOutput {n : Nat} (basis : Basis n) (positive : 0<n) : Vector n :=
  fun i => ((Core.reduce (LLLInputBasis.fromBasis basis) positive).row ⟨0,positive⟩)[i]

/-- Dimension-parametric exact native LLL quality; no entry precision restriction is needed. -/
theorem native_correct {n : Nat} (t : Nat) (positive : 0<n) (cutoff : n≤4*t)
    (basis : Basis n) (fullRank : basis.det≠0) :
    HermiteShortVector (2^t) 1 basis (nativeOutput basis positive) := by
  have independent := LLLInputBasis.fromBasis_independent basis fullRank
  exact first_short t cutoff basis (Core.reduce (LLLInputBasis.fromBasis basis) positive) positive
    (Core.reduce_independent _ positive independent) (Core.reduce_reduced _ positive independent)
    (reduce_fullDet _ positive independent) (Core.reduce_lattice _ positive)

/-- The deterministic integer reducer at cutoff 64. -/
theorem LLL64_correct {p n : Nat} (positive : 0<n) (dimension : n≤p) (cutoff : p≤64)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector (2^16) 1 basis (nativeOutput basis positive) := by
  exact native_correct 16 positive (by omega) basis input.1

/-- The deterministic integer reducer at cutoff 128. -/
theorem LLL128_correct {p n : Nat} (positive : 0<n) (dimension : n≤p) (cutoff : p≤128)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector (2^32) 1 basis (nativeOutput basis positive) := by
  exact native_correct 32 positive (by omega) basis input.1

/-- The deterministic integer reducer at cutoff 256. -/
theorem LLL256_correct {p n : Nat} (positive : 0<n) (dimension : n≤p) (cutoff : p≤256)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector (2^64) 1 basis (nativeOutput basis positive) := by
  exact native_correct 64 positive (by omega) basis input.1

/-- The deterministic integer reducer at cutoff 512. -/
theorem LLL512_correct {p n : Nat} (positive : 0<n) (dimension : n≤p) (cutoff : p≤512)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector (2^128) 1 basis (nativeOutput basis positive) := by
  exact native_correct 128 positive (by omega) basis input.1

/-- The deterministic integer reducer at cutoff 1024. -/
theorem LLL1024_correct {p n : Nat} (positive : 0<n) (dimension : n≤p) (cutoff : p≤1024)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector (2^256) 1 basis (nativeOutput basis positive) := by
  exact native_correct 256 positive (by omega) basis input.1

end HermiteSVP.Lll.TargetHermite
