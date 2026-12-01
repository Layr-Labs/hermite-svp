import RiscvCandidate.LLLSizeBounds

/-! Hadamard's bound applied to the proper leading Gram determinants. -/
namespace HermiteSVP.RiscvCandidate
open Hex Hex.Internal
set_option maxRecDepth 10000

theorem native_gramDet_hadamard {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (k : Nat) (hk : k ≤ n) :
    Hex.GramSchmidt.Int.gramDet b k hk ≤ 2 ^ (35 * k) := by
  have cap := initial_norm_bound_35 nle b fits
  have hgram (i : Nat) (hi : i < n) : 0 ≤ gramNorm b i ∧ gramNorm b i ≤ 2 ^ 35 := by
    let j : Fin n := ⟨i, hi⟩
    have eq : gramNorm b i = gsoNorm b j := by
      unfold gramNorm
      rw [dif_pos hi]
      rfl
    have diag := Hex.GramSchmidt.Int.coeffs_diag b i hi
    change gsoCoeff b j j = 1 at diag
    have estimate := gso_term_le_row_norm b j j
    rw [diag] at estimate
    have raw : (b.row j).normSq ≤ (2 : Int) ^ 35 := cap j
    have cast : (((b.row j).normSq : Int) : Rat) ≤ 2 ^ 35 := by exact_mod_cast raw
    rw [eq]
    exact ⟨gsoNorm_nonneg b j, (by simpa only [one_pow, one_mul] using estimate.trans cast)⟩
  have product :
      (Hex.GramSchmidt.Int.gramDet b k hk : Rat) ≤ (2 : Rat) ^ (35 * k) := by
    rw [Hex.GramSchmidt.Int.gramDet_eq_prod_normSq b independent, ← gramNorm_prod_range b k hk]
    calc
      _ ≤ ∏ _i ∈ Finset.range k, (2 : Rat) ^ 35 := by
        apply Finset.prod_le_prod
        · intro i hi
          exact (hgram i ((Finset.mem_range.mp hi).trans_le hk)).1
        · intro i hi
          exact (hgram i ((Finset.mem_range.mp hi).trans_le hk)).2
      _ = _ := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  exact_mod_cast product

theorem native_initial_potential_hadamard {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) : (LLLState.ofBasis b).potential ≤ 2 ^ 980 :=
  native_initial_potential_le_of_det_bound nle b 35
    (native_gramDet_hadamard nle b fits independent)

end HermiteSVP.RiscvCandidate
