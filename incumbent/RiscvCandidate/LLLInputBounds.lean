import RiscvCandidate.InputBounds
import RiscvCandidate.LLLBridge

/-!
Initial Gram-determinant and potential bounds for the actual native LLL
state, specialized to the finite RISC-V input domain.
-/

namespace HermiteSVP.RiscvCandidate

open Hex.Internal

theorem native_gramDet_bound {n : Nat} (hn : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (k : Nat) (hk : k ≤ n) :
    Hex.GramSchmidt.Int.gramDet b k hk ≤ 2 ^ (38 * k) := by
  have h := finite_gram_det_bound hn (hk.trans hn)
    (HexMatrixTheory.matrixEquiv b) fits (Fin.castLE hk)
  have he :
      HexMatrixTheory.matrixEquiv (Hex.GramSchmidt.leadingGramMatrixInt b k hk) =
        fun i j : Fin k => ∑ a : Fin n,
          HexMatrixTheory.matrixEquiv b (Fin.castLE hk i) a *
            HexMatrixTheory.matrixEquiv b (Fin.castLE hk j) a := by
    rw [Hex.GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram,
      matrixEquiv_principal, matrixEquiv_gram]
    rfl
  unfold Hex.GramSchmidt.Int.gramDet
  rw [HexMatrixTheory.bareiss_eq_mathlib_det, he]
  apply Int.toNat_le.mpr
  exact (le_abs_self _).trans (by exact_mod_cast h)

theorem native_initial_potential_le_of_det_bound {n : Nat} (hn : n ≤ 8)
    (b : Hex.Matrix Int n n) (rowBits : Nat)
    (detBound : ∀ k (hk : k ≤ n), Hex.GramSchmidt.Int.gramDet b k hk ≤ 2 ^ (rowBits * k)) :
    (LLLState.ofBasis b).potential ≤ 2 ^ (rowBits * 28) := by
  have hv := HexLLLTheory.LLLState.ofBasis_valid b
  rw [LLLState.potential_eq_gramDetProduct _ hv]
  have fold_eq (f : Fin (n - 1) → Nat) :
      Fin.foldl (n - 1) (fun acc i => acc * f i) 1 = ∏ i, f i := by
    rw [Fin.foldl_eq_finRange_foldl, Fin.prod_univ_def, List.prod_eq_foldl,
      List.foldl_map]
  rw [fold_eq]
  have hsum : (∑ i : Fin (n - 1), (i.val + 1)) ≤ 28 := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => i),
      Finset.sum_range_id]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    have hm : (n - 1) * (n - 1 - 1) ≤ 42 :=
      Nat.mul_le_mul (show n - 1 ≤ 7 by omega) (show n - 1 - 1 ≤ 6 by omega)
    omega
  have hprod := Finset.prod_le_prod' (s := Finset.univ)
    (fun (i : Fin (n - 1)) _ => detBound (i.val + 1)
      (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1))))
  calc
    _ ≤ ∏ i : Fin (n - 1), 2 ^ (rowBits * (i.val + 1)) := hprod
    _ = 2 ^ (rowBits * ∑ i : Fin (n - 1), (i.val + 1)) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ 2 ^ (rowBits * 28) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hsum)

theorem native_initial_potential_le {n : Nat} (hn : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b)) :
    (LLLState.ofBasis b).potential ≤ 2 ^ 1064 :=
  native_initial_potential_le_of_det_bound hn b 38 (native_gramDet_bound hn b fits)
theorem native_initial_potential_bound {n : Nat} (hn : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b)) :
    (LLLState.ofBasis b).potential < 2 ^ 1400 :=
  (native_initial_potential_le hn b fits).trans_lt
    (Nat.pow_lt_pow_right (a := 2) (m := 1064) (n := 1400) (by decide) (by decide))

theorem hexBasis_initial_potential_bound {n : Nat} (hn : n ≤ 8)
    (basis : Basis n) (fits : EntriesFit riscvEntryBits basis) :
    (LLLState.ofBasis (hexBasis basis)).potential < 2 ^ 1400 := by
  apply native_initial_potential_bound hn
  intro i j
  have he : HexMatrixTheory.matrixEquiv (hexBasis basis) = basis.transpose :=
    HexMatrixTheory.matrixEquiv.apply_symm_apply basis.transpose
  rw [he]
  exact fits j i

end HermiteSVP.RiscvCandidate
