import SvpTriangularRounding

/-! Integer change-of-basis and denominator-clearing lemmas for the offline
preprocessor. They do not depend on Hex or change the scored judge. -/

open Matrix
open scoped Matrix

namespace HermiteSVP.Precision

/-- Two full-rank integer bases of the same column lattice differ by an
integer unimodular change of basis. -/
theorem unimodular_of_same_integer_lattice {t : ℕ} (A C : Basis t)
    (hA : A.det ≠ 0) (hL : ∀ w, InLattice A w ↔ InLattice C w) :
    ∃ U : Basis t, A * U = C ∧ |(U.det : ℝ)| = 1 := by
  have hcomb (X Y : Basis t) (h : ∀ w, InLattice Y w → InLattice X w) :
      ∃ U : Basis t, X * U = Y := by
    have hcol (i : Fin t) : InLattice Y (fun j => Y j i) := by
      classical
      refine ⟨fun j => if j = i then 1 else 0, fun j => ?_⟩
      simp [mul_ite]
    choose z hz using fun i => h (fun j => Y j i) (hcol i)
    refine ⟨Matrix.of fun j i => z i j, ?_⟩
    ext j i
    exact (hz i j).symm
  obtain ⟨U, hU⟩ := hcomb A C fun w => (hL w).mpr
  obtain ⟨V, hV⟩ := hcomb C A fun w => (hL w).mp
  have he : (A * U) * V = A := by rw [hU, hV]
  have he' := congrArg Matrix.det he
  simp only [Matrix.det_mul, mul_assoc] at he'
  have huv : U.det * V.det = 1 := mul_left_cancel₀ hA (he'.trans (mul_one _).symm)
  have ha : U.det.natAbs * V.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, huv]
    rfl
  have hu : U.det.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨V.det.natAbs, ha.symm⟩
  have hur : (U.det.natAbs : ℝ) = 1 := by exact_mod_cast hu
  exact ⟨U, hU, by simpa using hur⟩

/-- Clear denominators using a single positive integer scale. No bound on
the size of this intermediate integer basis is used by the benchmark. -/
theorem clear_denominators {t : ℕ} (B : Matrix (Fin t) (Fin t) ℚ) :
    ∃ (d : ℕ) (A : Basis t), 0 < d ∧
      castBasis A = (d : ℝ) • B.map (fun x : ℚ => (x : ℝ)) := by
  let s : Finset (Fin t × Fin t) := Finset.univ
  let f (p : Fin t × Fin t) := (B p.1 p.2).den
  let d : ℕ := ∏ p ∈ s, f p
  have hd : 0 < d := Finset.prod_pos fun p _ => (B p.1 p.2).den_pos
  refine ⟨d, Matrix.of (fun i j => ((d / f (i,j) : ℕ) : ℤ) * (B i j).num), hd, ?_⟩
  ext i j
  have hdiv : f (i, j) ∣ d := Finset.dvd_prod_of_mem f (Finset.mem_univ (i, j))
  have hc : (d / f (i, j)) * f (i, j) = d := Nat.div_mul_cancel hdiv
  change (↑(((d / f (i, j) : ℕ) : ℤ) * (B i j).num) : ℝ) = (d : ℝ) * (B i j : ℝ)
  have hcf : (↑(d / f (i, j)) : ℝ) * ((B i j).den : ℝ) = d := by
    exact_mod_cast hc
  have hq : (B i j : ℝ) * ((B i j).den : ℝ) = (B i j).num := by
    exact_mod_cast Rat.mul_den_eq_num (B i j)
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [← hq]
  calc
    (↑(d / f (i, j)) : ℝ) * ((B i j : ℝ) * ((B i j).den : ℝ)) =
        ((↑(d / f (i, j)) : ℝ) * ((B i j).den : ℝ)) * (B i j : ℝ) := by ring
    _ = _ := by rw [hcf]


/-- Undo the common denominator-clearing scale on a short vector. -/
theorem transfer_from_positive_scale {t : ℕ} (ht : 0 < t)
    (B : Square t) {s c : ℝ} (hs : 0 < s)
    (hshort : ∃ v ∈ realColumnLattice (s • B), v ≠ 0 ∧
      ‖v‖ ≤ c * rootDet |(s • B).det| t) :
    ∃ v ∈ realColumnLattice B, v ≠ 0 ∧ ‖v‖ ≤ c * rootDet |B.det| t := by
  obtain ⟨v, hv, hv0, hlen⟩ := hshort
  let f : Space t →ₗ[ℤ] Space t :=
    ((s⁻¹ • LinearMap.id : Space t →ₗ[ℝ] Space t)).restrictScalars ℤ
  have hsub : realColumnLattice (s • B) ≤ (realColumnLattice B).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change s⁻¹ • column (s • B) i ∈ realColumnLattice B
    rw [show column (s • B) i = s • column B i from rfl, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨s⁻¹ • v, hsub hv, smul_ne_zero (inv_ne_zero hs.ne') hv0, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hs _),
    rootDet_mul _ _ _ (pow_nonneg hs.le _) (abs_nonneg _), rootDet_pow hs.le ht.ne'] at hlen
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  calc
    s⁻¹ * ‖v‖ ≤ s⁻¹ * (c * (s * rootDet |B.det| t)) :=
      mul_le_mul_of_nonneg_left hlen (inv_nonneg.mpr hs.le)
    _ = c * rootDet |B.det| t := by field_simp [hs.ne']

end HermiteSVP.Precision
