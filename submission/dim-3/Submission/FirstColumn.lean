import Challenge

namespace HermiteSVP.RiscvChallenge

abbrev gn : Nat := 3422058283
abbrev gd : Nat := 964715

/-- `k = 1` short-vector proof: outputting `[B_{0,0}]` achieves ratio `1 ≤ gn / gd`. -/
theorem dim1_short {p : Nat} (_hp : 1 ≤ p) (_hp3 : p ≤ 3)
    (basis : Basis 1) (input : RiscvDimensionInput p basis) :
    HermiteShortVector gn gd basis (fun _ => basis 0 0) := by
  obtain ⟨hdet, _⟩ := input
  have hdet_eq : basis.det = basis 0 0 := Matrix.det_fin_one basis
  have hnz : basis 0 0 ≠ 0 := by intro h; exact hdet (hdet_eq.trans h)
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hnz (congrFun hzero 0)
  · refine ⟨fun _ => 1, fun i => ?_⟩
    fin_cases i
    simp
  · unfold HermiteLengthBound squaredNorm
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_pow]
    rw [Real.sqrt_sq_eq_abs, hdet_eq, ← Int.cast_abs]
    simp only [Nat.cast_one, inv_one, Real.rpow_one, Int.cast_abs]
    have hpos : (0 : ℝ) ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
    have hge1 : (1 : ℝ) ≤ (gn : ℝ) / (gd : ℝ) := by norm_num [gn, gd]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 hpos

/-! ## `k = 2` lemmas (`p ∈ {2, 3}`) -/

theorem dim2_length_of_sq_le (basis : Basis 2) (hdet : basis.det ≠ 0) (v : Vector 2)
    (hsq : squaredNorm v ≤ 131071 * |basis.det|) :
    HermiteLengthBound gn gd basis v := by
  unfold HermiteLengthBound
  rw [Real.sqrt_le_iff]
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast abs_pos.mpr hdet
  refine ⟨by positivity, ?_⟩
  rw [mul_pow]
  have hrpow : ((|(basis.det : ℝ)|) ^ ((2 : ℝ)⁻¹)) ^ 2 = |(basis.det : ℝ)| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]; norm_num
  simp only [Nat.cast_ofNat]
  rw [hrpow]
  have hsqR : (squaredNorm v : ℝ) ≤ 131071 * |(basis.det : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hsq
  have hfrac : (131071 : ℝ) ≤ ((gn : ℝ) / (gd : ℝ)) ^ 2 := by norm_num [gn, gd]
  exact hsqR.trans (mul_le_mul_of_nonneg_right hfrac hdet_pos.le)

theorem sub_det2_inLattice (basis : Basis 2) (m0 m1 : Int) :
    InLattice basis ![basis 0 0 - m0 * basis.det, basis 1 0 - m1 * basis.det] := by
  refine ⟨![1 - m0 * basis 1 1 + m1 * basis 0 1, m0 * basis 1 0 - m1 * basis 0 0], ?_⟩
  intro i; fin_cases i <;> simp [Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

theorem abs_det2_axis_inLattice (basis : Basis 2) :
    InLattice basis ![|basis.det|, 0] := by
  by_cases h : 0 ≤ basis.det
  · rw [abs_of_nonneg h]
    refine ⟨![basis 1 1, -basis 1 0], fun i => ?_⟩
    fin_cases i <;> simp [Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  · have hlt : basis.det < 0 := lt_of_not_ge h
    rw [abs_of_neg hlt]
    refine ⟨![-basis 1 1, basis 1 0], fun i => ?_⟩
    fin_cases i <;> simp [Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Shared centered remainder `r(z, A)` for `|z| ≤ 131071` and `1 ≤ A ≤ 262143`. -/
def biasNat (A : Nat) : Nat := 131072 * A + A / 2

def centeredRem (z : Int) (A : Nat) : Int :=
  (((z + (biasNat A : Int)).toNat % A : Nat) : Int) - ((A / 2 : Nat) : Int)

theorem centeredRem_zero (A : Nat) (hA : 1 ≤ A) : centeredRem 0 A = 0 := by
  unfold centeredRem biasNat
  simp only [zero_add, Int.toNat_natCast]
  have hmod : (131072 * A + A / 2) % A = A / 2 := by
    by_cases h1 : A = 1
    · subst h1; decide
    · have hlt : A / 2 < A := Nat.div_lt_self (by omega) (by decide)
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod, sub_self]

theorem centeredRem_mod_and_bound (z : Int) (A : Nat) (hA : 1 ≤ A) (hA_hi : A ≤ 262143)
    (hz : |z| ≤ 131071) :
    (∃ q : Int, z - centeredRem z A = q * (A : Int)) ∧
      centeredRem z A ^ 2 ≤ ((A / 2 : Nat) : Int) ^ 2 ∧
      |centeredRem z A| ≤ 131071 := by
  have hz_bounds := abs_le.mp hz
  have hbias_eq : (biasNat A : Int) = 131072 * (A : Int) + ((A / 2 : Nat) : Int) := by
    unfold biasNat; push_cast; ring
  have hnum_nonneg : 0 ≤ z + (biasNat A : Int) := by unfold biasNat at *; omega
  set m : Nat := (z + (biasNat A : Int)).toNat
  have hm_int : (m : Int) = z + (biasNat A : Int) := Int.toNat_of_nonneg hnum_nonneg
  have hrem_lt : m % A < A := Nat.mod_lt _ (by omega)
  have hdiv : m = (m / A) * A + m % A := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod m A).symm
  have hdivZ : (m : Int) = ((m / A : Nat) : Int) * (A : Int) + ((m % A : Nat) : Int) := by
    have hc := congrArg (fun k : Nat => (k : Int)) hdiv
    simpa only [Nat.cast_add, Nat.cast_mul] using hc
  have hr_eq : centeredRem z A = ((m % A : Nat) : Int) - ((A / 2 : Nat) : Int) := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨((m / A : Nat) : Int) - 131072, ?_⟩
    rw [hr_eq, sub_mul]
    linarith [hm_int, hbias_eq, hdivZ]
  · have h_le : |((m % A : Nat) : Int) - ((A / 2 : Nat) : Int)| ≤ ((A / 2 : Nat) : Int) := by
      rw [abs_le]; omega
    rw [hr_eq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h_le 2
  · rw [hr_eq, abs_le]; omega

theorem dim2_centered_short {p : Nat} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (basis : Basis 2) (input : RiscvDimensionInput p basis)
    (hA_hi : basis.det.natAbs ≤ 262143) :
    let A := basis.det.natAbs
    let r0 := centeredRem (basis 0 0) A
    let r1 := centeredRem (basis 1 0) A
    let out : Vector 2 := if r0 = 0 ∧ r1 = 0 then ![(A : Int), 0] else ![r0, r1]
    HermiteShortVector gn gd basis out := by
  obtain ⟨hdet, hentries⟩ := input
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  intro A r0 r1 out
  have hA_pos : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)
  have hA_abs : (A : Int) = |basis.det| := Int.natCast_natAbs basis.det
  have ha0 : |basis 0 0| ≤ 131071 := by
    have h := hentries 0 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha1 : |basis 1 0| ≤ 131071 := by
    have h := hentries 1 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  obtain ⟨⟨q0, hq0⟩, hr0_sq, _⟩ := centeredRem_mod_and_bound (basis 0 0) A hA_pos hA_hi ha0
  obtain ⟨⟨q1, hq1⟩, hr1_sq, _⟩ := centeredRem_mod_and_bound (basis 1 0) A hA_pos hA_hi ha1
  by_cases hzero : r0 = 0 ∧ r1 = 0
  · rw [show out = ![(A : Int), 0] from ite_eq_left_iff.mpr (fun h => (h hzero).elim)]
    have hcol_nz : basis 0 0 ≠ 0 ∨ basis 1 0 ≠ 0 := by
      by_contra! hall; apply hdet; rw [Matrix.det_fin_two, hall.1, hall.2]; ring
    have hA_le_M : A ≤ 131071 := by
      rcases hcol_nz with h0 | h1
      · have hdvd : (A : Int) ∣ basis 0 0 := ⟨q0, by dsimp [r0] at hzero; linarith [hzero.1]⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.ofNat_dvd_left.mp hdvd)
        have hb := hentries 0 0; rw [hbits] at hb; omega
      · have hdvd : (A : Int) ∣ basis 1 0 := ⟨q1, by dsimp [r1] at hzero; linarith [hzero.2]⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h1) (Int.ofNat_dvd_left.mp hdvd)
        have hb := hentries 1 0; rw [hbits] at hb; omega
    refine ⟨?_, hA_abs ▸ abs_det2_axis_inLattice basis, ?_⟩
    · intro hz; have := congrFun hz 0; simp at this; omega
    · apply dim2_length_of_sq_le basis hdet
      simp only [squaredNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hA_abs]
      have hA_int : (A : Int) ≤ 131071 := by exact_mod_cast hA_le_M
      nlinarith
  · rw [show out = ![r0, r1] from ite_eq_right_iff.mpr (fun h => (hzero h).elim)]
    refine ⟨?_, ?_, ?_⟩
    · intro hz; exact hzero ⟨by simpa using congrFun hz 0, by simpa using congrFun hz 1⟩
    · have hsign : ∃ s : Int, (A : Int) = s * basis.det := by
        rw [hA_abs]
        by_cases hd : 0 ≤ basis.det
        · exact ⟨1, by simp [abs_of_nonneg hd]⟩
        · exact ⟨-1, by simp [abs_of_neg (lt_of_not_ge hd)]⟩
      obtain ⟨s, hs⟩ := hsign
      have heq : (![r0, r1] : Vector 2) =
          ![basis 0 0 - (q0 * s) * basis.det, basis 1 0 - (q1 * s) * basis.det] := by
        ext i; fin_cases i <;> (simp [mul_assoc, ← hs]; dsimp [r0, r1]; linarith [hq0, hq1])
      rw [heq]; exact sub_det2_inLattice basis (q0 * s) (q1 * s)
    · apply dim2_length_of_sq_le basis hdet
      simp only [squaredNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hA_abs]
      have hh_le : ((A / 2 : Nat) : Int) ≤ 131071 := by omega
      have h2h : 2 * ((A / 2 : Nat) : Int) ≤ (A : Int) := by omega
      dsimp [r0, r1]; nlinarith

theorem dim2_large_det_short {p : Nat} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    (basis : Basis 2) (input : RiscvDimensionInput p basis)
    (hA_lo : 262144 ≤ basis.det.natAbs) :
    HermiteShortVector gn gd basis ![basis 0 0, basis 1 0] := by
  obtain ⟨hdet, hentries⟩ := input
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have ha0 : |basis 0 0| ≤ 131071 := by
    have h := hentries 0 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha1 : |basis 1 0| ≤ 131071 := by
    have h := hentries 1 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  refine ⟨?_, ⟨![1, 0], fun i => by fin_cases i <;> simp [Fin.sum_univ_two]⟩, ?_⟩
  · intro hz
    have z0 : basis 0 0 = 0 := by simpa using congrFun hz 0
    have z1 : basis 1 0 = 0 := by simpa using congrFun hz 1
    apply hdet; rw [Matrix.det_fin_two, z0, z1]; ring
  · apply dim2_length_of_sq_le basis hdet
    simp only [squaredNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet_ge : (262144 : Int) ≤ |basis.det| := by rw [← Int.natCast_natAbs]; exact_mod_cast hA_lo
    have h0sq : basis 0 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have h1sq : basis 1 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    nlinarith

/-! ## `k = 3` lemmas (`p = 3`) -/

/-- Unified `k = 3` length bound: `4 * (squaredNorm v)^3 ≤ 27 * 131071^4 * (det B)^2`
implies `HermiteLengthBound gn gd B v`. -/
theorem dim3_length_of_cube_le (basis : Basis 3) (hdet : basis.det ≠ 0) (v : Vector 3)
    (hcube : 4 * squaredNorm v ^ 3 ≤ 27 * 131071 ^ 4 * basis.det ^ 2) :
    HermiteLengthBound gn gd basis v := by
  unfold HermiteLengthBound
  have hsq_nn : (0 : Int) ≤ squaredNorm v :=
    Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hsqR_nn : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by exact_mod_cast hsq_nn
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast abs_pos.mpr hdet
  set L : ℝ := Real.sqrt (squaredNorm v : ℝ)
  set R : ℝ := (gn : ℝ) / (gd : ℝ) * (|(basis.det : ℝ)|) ^ ((3 : ℝ)⁻¹)
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) hR_nn
  have hL6 : L ^ 6 = ((squaredNorm v : ℝ)) ^ 3 := by
    calc L ^ 6 = (L ^ 2) ^ 3 := by ring
      _ = ((squaredNorm v : ℝ)) ^ 3 := by rw [Real.sq_sqrt hsqR_nn]
  have hR6 : R ^ 6 = ((gn : ℝ) / (gd : ℝ)) ^ 6 * ((basis.det : ℝ)) ^ 2 := by
    dsimp [R]
    rw [mul_pow]
    have hrpow : ((|(basis.det : ℝ)|) ^ ((3 : ℝ)⁻¹)) ^ 6 = ((basis.det : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
      norm_num [sq_abs]
    rw [hrpow]
  simp only [Nat.cast_ofNat] at *
  rw [hL6, hR6]
  have hcubeR : (4 : ℝ) * ((squaredNorm v : ℝ)) ^ 3 ≤ 27 * 131071 ^ 4 * ((basis.det : ℝ)) ^ 2 := by
    exact_mod_cast hcube
  have hfrac : (27 * 131071 ^ 4 : ℝ) ≤ 4 * ((gn : ℝ) / (gd : ℝ)) ^ 6 := by
    norm_num [gn, gd]
  have hdet2_nn : (0 : ℝ) ≤ ((basis.det : ℝ)) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hfrac hdet2_nn]

/-- 3D sublattice membership via explicit adjugate identity `B · adj(B) = (det B) · I_3`. -/
theorem sub_det3_inLattice (basis : Basis 3) (m0 m1 m2 : Int) :
    InLattice basis ![basis 0 0 - m0 * basis.det, basis 1 0 - m1 * basis.det, basis 2 0 - m2 * basis.det] := by
  let c00 := basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1
  let c01 := basis 0 2 * basis 2 1 - basis 0 1 * basis 2 2
  let c02 := basis 0 1 * basis 1 2 - basis 0 2 * basis 1 1
  let c10 := basis 1 2 * basis 2 0 - basis 1 0 * basis 2 2
  let c11 := basis 0 0 * basis 2 2 - basis 0 2 * basis 2 0
  let c12 := basis 0 2 * basis 1 0 - basis 0 0 * basis 1 2
  let c20 := basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0
  let c21 := basis 0 1 * basis 2 0 - basis 0 0 * basis 2 1
  let c22 := basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0
  refine ⟨![1 - m0 * c00 - m1 * c01 - m2 * c02,
            -(m0 * c10 + m1 * c11 + m2 * c12),
            -(m0 * c20 + m1 * c21 + m2 * c22)], ?_⟩
  intro i
  fin_cases i <;>
    simp [Matrix.det_fin_three, Fin.sum_univ_three, c00, c01, c02, c10, c11, c12, c20, c21, c22] <;> ring

/-- 3D Cramer axis membership: `(|det B|, 0, 0) ∈ L(B)`. -/
theorem abs_det3_axis_inLattice (basis : Basis 3) :
    InLattice basis ![|basis.det|, 0, 0] := by
  let c00 := basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1
  let c10 := basis 1 2 * basis 2 0 - basis 1 0 * basis 2 2
  let c20 := basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0
  by_cases h : 0 ≤ basis.det
  · rw [abs_of_nonneg h]
    refine ⟨![c00, c10, c20], fun i => ?_⟩
    fin_cases i <;> simp [Matrix.det_fin_three, Fin.sum_univ_three, c00, c10, c20] <;> ring
  · rw [abs_of_neg (lt_of_not_ge h)]
    refine ⟨![-c00, -c10, -c20], fun i => ?_⟩
    fin_cases i <;> simp [Matrix.det_fin_three, Fin.sum_univ_three, c00, c10, c20] <;> ring

/-- `k = 3` centered-modulo short-vector theorem (`1 ≤ A ≤ 262143`). -/
theorem dim3_centered_short (basis : Basis 3) (input : RiscvDimensionInput 3 basis)
    (hA_hi : basis.det.natAbs ≤ 262143) :
    let A := basis.det.natAbs
    let r0 := centeredRem (basis 0 0) A
    let r1 := centeredRem (basis 1 0) A
    let r2 := centeredRem (basis 2 0) A
    let out : Vector 3 := if r0 = 0 ∧ r1 = 0 ∧ r2 = 0 then ![(A : Int), 0, 0] else ![r0, r1, r2]
    HermiteShortVector gn gd basis out := by
  obtain ⟨hdet, hentries⟩ := input
  have hbits : riscvDimensionEntryBits 3 = 17 := rfl
  intro A r0 r1 r2 out
  have hA_pos : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet)
  have hA_abs : (A : Int) = |basis.det| := Int.natCast_natAbs basis.det
  have hA2_eq : ((A : Int)) ^ 2 = basis.det ^ 2 := by rw [hA_abs, sq_abs]
  have ha0 : |basis 0 0| ≤ 131071 := by
    have h := hentries 0 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha1 : |basis 1 0| ≤ 131071 := by
    have h := hentries 1 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha2 : |basis 2 0| ≤ 131071 := by
    have h := hentries 2 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  obtain ⟨⟨q0, hq0⟩, hr0_sq, _⟩ := centeredRem_mod_and_bound (basis 0 0) A hA_pos hA_hi ha0
  obtain ⟨⟨q1, hq1⟩, hr1_sq, _⟩ := centeredRem_mod_and_bound (basis 1 0) A hA_pos hA_hi ha1
  obtain ⟨⟨q2, hq2⟩, hr2_sq, _⟩ := centeredRem_mod_and_bound (basis 2 0) A hA_pos hA_hi ha2
  by_cases hzero : r0 = 0 ∧ r1 = 0 ∧ r2 = 0
  · rw [show out = ![(A : Int), 0, 0] from ite_eq_left_iff.mpr (fun h => (h hzero).elim)]
    have hcol_nz : basis 0 0 ≠ 0 ∨ basis 1 0 ≠ 0 ∨ basis 2 0 ≠ 0 := by
      by_contra! hall
      apply hdet
      rw [Matrix.det_fin_three, hall.1, hall.2.1, hall.2.2]; ring
    have hA_le_M : A ≤ 131071 := by
      rcases hcol_nz with h0 | h1 | h2
      · have hdvd : (A : Int) ∣ basis 0 0 := ⟨q0, by dsimp [r0] at hzero; linarith [hzero.1]⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.ofNat_dvd_left.mp hdvd)
        have hb := hentries 0 0; rw [hbits] at hb; omega
      · have hdvd : (A : Int) ∣ basis 1 0 := ⟨q1, by dsimp [r1] at hzero; linarith [hzero.2.1]⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h1) (Int.ofNat_dvd_left.mp hdvd)
        have hb := hentries 1 0; rw [hbits] at hb; omega
      · have hdvd : (A : Int) ∣ basis 2 0 := ⟨q2, by dsimp [r2] at hzero; linarith [hzero.2.2]⟩
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h2) (Int.ofNat_dvd_left.mp hdvd)
        have hb := hentries 2 0; rw [hbits] at hb; omega
    refine ⟨?_, hA_abs ▸ abs_det3_axis_inLattice basis, ?_⟩
    · intro hz; have := congrFun hz 0; simp at this; omega
    · apply dim3_length_of_cube_le basis hdet
      simp only [squaredNorm, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 4 * ((A : Int) ^ 2 + 0 ^ 2 + 0 ^ 2) ^ 3 ≤ 27 * 131071 ^ 4 * basis.det ^ 2
      rw [← hA2_eq]
      have hA_int : (A : Int) ≤ 131071 := by exact_mod_cast hA_le_M
      have hA_nn : (0 : Int) ≤ (A : Int) := by positivity
      have hA4 : (A : Int) ^ 4 ≤ 131071 ^ 4 := pow_le_pow_left₀ hA_nn hA_int 4
      calc 4 * ((A : Int) ^ 2 + 0 ^ 2 + 0 ^ 2) ^ 3
          = 4 * (A : Int) ^ 4 * (A : Int) ^ 2 := by ring
        _ ≤ 27 * 131071 ^ 4 * (A : Int) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith
  · rw [show out = ![r0, r1, r2] from ite_eq_right_iff.mpr (fun h => (hzero h).elim)]
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      exact hzero ⟨by simpa using congrFun hz 0, by simpa using congrFun hz 1, by simpa using congrFun hz 2⟩
    · have hsign : ∃ s : Int, (A : Int) = s * basis.det := by
        rw [hA_abs]
        by_cases hd : 0 ≤ basis.det
        · exact ⟨1, by simp [abs_of_nonneg hd]⟩
        · exact ⟨-1, by simp [abs_of_neg (lt_of_not_ge hd)]⟩
      obtain ⟨s, hs⟩ := hsign
      have heq : (![r0, r1, r2] : Vector 3) =
          ![basis 0 0 - (q0 * s) * basis.det, basis 1 0 - (q1 * s) * basis.det, basis 2 0 - (q2 * s) * basis.det] := by
        ext i; fin_cases i <;> (simp [mul_assoc, ← hs]; dsimp [r0, r1, r2]; linarith [hq0, hq1, hq2])
      rw [heq]; exact sub_det3_inLattice basis (q0 * s) (q1 * s) (q2 * s)
    · apply dim3_length_of_cube_le basis hdet
      simp only [squaredNorm, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 4 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) ^ 3 ≤ 27 * 131071 ^ 4 * basis.det ^ 2
      rw [← hA2_eq]
      set h : Int := ((A / 2 : Nat) : Int)
      have hh_nn : 0 ≤ h := by positivity
      have hh_le : h ≤ 131071 := by dsimp [h]; omega
      have h2h : 2 * h ≤ (A : Int) := by dsimp [h]; omega
      have hsum_le : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 ≤ 3 * h ^ 2 := by
        dsimp [r0, r1, r2]; linarith [hr0_sq, hr1_sq, hr2_sq]
      have hsum_nn : 0 ≤ r0 ^ 2 + r1 ^ 2 + r2 ^ 2 := by positivity
      have hcube1 : (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) ^ 3 ≤ (3 * h ^ 2) ^ 3 :=
        pow_le_pow_left₀ hsum_nn hsum_le 3
      have hh4 : h ^ 4 ≤ 131071 ^ 4 := pow_le_pow_left₀ hh_nn hh_le 4
      have h4h2 : 4 * h ^ 2 ≤ (A : Int) ^ 2 := by nlinarith
      calc 4 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) ^ 3
          ≤ 4 * (3 * h ^ 2) ^ 3 := by linarith
        _ = 27 * h ^ 4 * (4 * h ^ 2) := by ring
        _ ≤ 27 * 131071 ^ 4 * (4 * h ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 27 * 131071 ^ 4 * (A : Int) ^ 2 := by
          apply mul_le_mul_of_nonneg_left h4h2 (by norm_num)

/-- `k = 3` large-determinant short-vector theorem (`262144 ≤ A`). -/
theorem dim3_large_det_short (basis : Basis 3) (input : RiscvDimensionInput 3 basis)
    (hA_lo : 262144 ≤ basis.det.natAbs) :
    HermiteShortVector gn gd basis ![basis 0 0, basis 1 0, basis 2 0] := by
  obtain ⟨hdet, hentries⟩ := input
  have hbits : riscvDimensionEntryBits 3 = 17 := rfl
  have ha0 : |basis 0 0| ≤ 131071 := by
    have h := hentries 0 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha1 : |basis 1 0| ≤ 131071 := by
    have h := hentries 1 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  have ha2 : |basis 2 0| ≤ 131071 := by
    have h := hentries 2 0; rw [hbits] at h
    rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_sub_one_of_lt h
  refine ⟨?_, ⟨![1, 0, 0], fun i => by fin_cases i <;> simp [Fin.sum_univ_three]⟩, ?_⟩
  · intro hz
    have z0 : basis 0 0 = 0 := by simpa using congrFun hz 0
    have z1 : basis 1 0 = 0 := by simpa using congrFun hz 1
    have z2 : basis 2 0 = 0 := by simpa using congrFun hz 2
    apply hdet; rw [Matrix.det_fin_three, z0, z1, z2]; ring
  · apply dim3_length_of_cube_le basis hdet
    simp only [squaredNorm, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    change 4 * (basis 0 0 ^ 2 + basis 1 0 ^ 2 + basis 2 0 ^ 2) ^ 3 ≤ 27 * 131071 ^ 4 * basis.det ^ 2
    have h0sq : basis 0 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have h1sq : basis 1 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    have h2sq : basis 2 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha2 2
    have hsum_le : basis 0 0 ^ 2 + basis 1 0 ^ 2 + basis 2 0 ^ 2 ≤ 3 * 131071 ^ 2 := by linarith
    have hsum_nn : 0 ≤ basis 0 0 ^ 2 + basis 1 0 ^ 2 + basis 2 0 ^ 2 := by positivity
    have hcube1 : (basis 0 0 ^ 2 + basis 1 0 ^ 2 + basis 2 0 ^ 2) ^ 3 ≤ (3 * 131071 ^ 2) ^ 3 :=
      pow_le_pow_left₀ hsum_nn hsum_le 3
    have hdet2 : (262144 : Int) ^ 2 ≤ basis.det ^ 2 := by
      rw [← sq_abs basis.det]
      have hge : (262144 : Int) ≤ |basis.det| := by rw [← Int.natCast_natAbs]; exact_mod_cast hA_lo
      exact pow_le_pow_left₀ (by positivity) hge 2
    linarith

end HermiteSVP.RiscvChallenge
