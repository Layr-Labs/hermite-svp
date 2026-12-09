import Challenge

namespace HermiteSVP

/-- A prefix proof can be submitted on any lower supported track with the same
program, budgets and encodings. -/
theorem RiscvPrefixCertificate.of_le {n m W S a b : Nat} {image : Riscv.Image}
    (h : RiscvPrefixCertificate n image W S a b) (hm : SupportedDimension m) (hle : m ≤ n) :
    RiscvPrefixCertificate m image W S a b :=
  { h with dimension := hm, covered := fun p k hk hkp hpm => h.covered p k hk hkp (hpm.trans hle) }

/-- Positive success probability gives a nonzero determinant-bounded lattice vector
for each eligible basis, even without choosing a particular random execution. -/
theorem RiscvPrefixCertificate.exists_shortVector {n k W S a b : Nat} {image : Riscv.Image}
    (h : RiscvPrefixCertificate n image W S a b) (hk : 0 < k) (hkn : k ≤ n)
    (basis : Basis k) (input : RiscvDimensionInput n basis) :
    ∃ v, HermiteShortVector a b basis v := by
  have success := ((h.covered n k hk hkn le_rfl).2 basis input).2
  have positive : 0 < REQUIRED_SUCCESS_PROBABILITY := by
    unfold REQUIRED_SUCCESS_PROBABILITY
    exact ENNReal.div_pos (by norm_num) (by simp)
  obtain ⟨result, _, _, short⟩ := (OracleComp.prEvent_pos_iff _ _).mp (positive.trans_le success)
  exact ⟨riscvDimensionOutput n k a b result.state, short⟩

end HermiteSVP
