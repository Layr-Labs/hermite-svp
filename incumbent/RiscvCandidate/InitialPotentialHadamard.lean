import RiscvCandidate.LLLSizeBounds

/-! Hadamard's bound applied to the proper leading Gram determinants. -/
namespace HermiteSVP.RiscvCandidate
open Hex Hex.Internal
set_option maxRecDepth 10000

theorem initial_gsoNorm_le_35 {n : Nat} (nle : n ≤ 8)
    (b : Hex.Matrix Int n n) (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (j : Fin n) : gsoNorm b j ≤ (2 ^ 35 : Nat) := by
  have diag := Hex.GramSchmidt.Int.coeffs_diag b j.val j.isLt
  change gsoCoeff b j j = 1 at diag
  have estimate := gso_term_le_row_norm b j j
  rw [diag] at estimate
  have raw : (b.row j).normSq ≤ (2 : Int) ^ 35 := initial_norm_bound_35 nle b fits j
  have cast : (((b.row j).normSq : Int) : Rat) ≤ (2 ^ 35 : Nat) := by exact_mod_cast raw
  simpa only [one_pow, one_mul] using estimate.trans cast

theorem native_gramDet_hadamard {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (k : Nat) (hk : k ≤ n) :
    Hex.GramSchmidt.Int.gramDet b k hk ≤ 2 ^ (35 * k) := by
  have hgram (i : Nat) (hi : i < n) : 0 ≤ gramNorm b i ∧ gramNorm b i ≤ 2 ^ 35 := by
    let j : Fin n := ⟨i, hi⟩
    have eq : gramNorm b i = gsoNorm b j := by
      unfold gramNorm
      rw [dif_pos hi]
      rfl
    rw [eq]
    exact ⟨gsoNorm_nonneg b j, by exact_mod_cast initial_gsoNorm_le_35 nle b fits j⟩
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

end HermiteSVP.RiscvCandidate
