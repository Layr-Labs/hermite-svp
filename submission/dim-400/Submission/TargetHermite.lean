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

/-- Exact integral envelope for the fourth root of the LLL Hermite factor.
    The two comparisons certify minimality for this particular envelope. -/
theorem envelope : (50/37 : Rat)^1023≤(2779634406731076061283386075274436 : Rat)^4 := by
  rw [div_pow,div_le_iff₀ (by positivity)]
  have h : (50:Nat)^1023≤2779634406731076061283386075274436^4*37^1023 := by decide
  have hq : (((50:Nat)^1023 : Nat) : Rat) ≤ (((2779634406731076061283386075274436:Nat)^4*(37:Nat)^1023 : Nat) : Rat) := by
    exact_mod_cast h
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq

theorem minimal : ((2779634406731076061283386075274435:Rat)^4)<(50/37 : Rat)^1023 := by
  rw [div_pow,lt_div_iff₀ (by positivity)]
  have h : (2779634406731076061283386075274435:Nat)^4*37^1023<50^1023 := by decide
  have hq : (((2779634406731076061283386075274435:Nat)^4*(37:Nat)^1023 : Nat) : Rat) < (((50:Nat)^1023 : Nat) : Rat) := by
    exact_mod_cast h
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq

theorem first_power_gamma {n m : Nat} (cutoff : n≤1024)
    (basis : Hex.Matrix Int n m) (positive : 0<n) (independent : basis.independent)
    (reduced : Hex.isLLLReduced basis (99/100) (1/2)) :
    (LLLGeometry.rowNorm basis ⟨0,positive⟩ : Rat)^n ≤
      (2779634406731076061283386075274436 : Rat)^(2*n)*(Hex.GramSchmidt.Int.gramDet basis n le_rfl : Rat) := by
  have exponent : (∑ j : Fin n,j.val)*2=(n-1)*n := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm _ 2]
    have twice := twice_fin_sum n
    omega
  have factor : (∏ j : Fin n,(50/37 : Rat)^j.val)≤(2779634406731076061283386075274436 : Rat)^(2*n) := by
    rw [Finset.prod_pow_eq_pow_sum]
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [←pow_mul,exponent,pow_mul,←pow_mul (2779634406731076061283386075274436:Rat),show 2*n*2=4*n by omega,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact (pow_le_pow_right₀ (by norm_num) (by omega : n-1≤1023)).trans envelope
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

/-- Certificate for the declared cutoff including all smaller ranks. -/
theorem first_short {n : Nat} (cutoff : n≤1024) (basis : Basis n)
    (b : Hex.Matrix Int n n) (positive : 0<n) (independent : b.independent)
    (reduced : Hex.isLLLReduced b (99/100) (1/2))
    (fullDet : Hex.GramSchmidt.Int.gramDet b n le_rfl=
      Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) n le_rfl)
    (lattice : ∀ v, Hex.Matrix.memLattice b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) :
    HermiteShortVector 2779634406731076061283386075274436 1 basis (fun i => (b.row ⟨0,positive⟩)[i]) := by
  refine ⟨LLLHermite.first_nonzero b positive independent,?_,?_⟩
  · apply LLLInputBasis.memLattice_to_input basis
    exact (lattice _).mp (Hex.Matrix.row_memLattice b ⟨0,positive⟩)
  · apply length_of_power positive 2779634406731076061283386075274436 basis _
    have powered := first_power_gamma cutoff b positive independent reduced
    have realPower : (LLLGeometry.rowNorm b ⟨0,positive⟩ : Real)^n≤
        (2779634406731076061283386075274436 : Real)^(2*n)*(Hex.GramSchmidt.Int.gramDet b n le_rfl : Real) := by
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
theorem native_correct {n : Nat} (positive : 0<n) (cutoff : n≤1024)
    (basis : Basis n) (fullRank : basis.det≠0) :
    HermiteShortVector 2779634406731076061283386075274436 1 basis (nativeOutput basis positive) := by
  have independent := LLLInputBasis.fromBasis_independent basis fullRank
  exact first_short cutoff basis (Core.reduce (LLLInputBasis.fromBasis basis) positive) positive
    (Core.reduce_independent _ positive independent) (Core.reduce_reduced _ positive independent)
    (reduce_fullDet _ positive independent) (Core.reduce_lattice _ positive)

theorem LLL1024_correct {p n : Nat} (positive : 0<n) (dimension : n≤p) (cutoff : p≤1024)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 2779634406731076061283386075274436 1 basis (nativeOutput basis positive) := by
  exact native_correct positive (by omega) basis input.1

end HermiteSVP.Lll.TargetHermite
