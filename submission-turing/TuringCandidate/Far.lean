import TuringCandidate.Defs

/-!
# A long enough last generator is `Far`

`far_of_bound`: if the first `k + 1` generators are independent and have entries
below `2 ^ m` (with `n ≤ m`), then `2 ^ J • cols k` is `Far` from the lattice of
the first `k` generators as soon as `8 * m ^ 2 ≤ J`.
-/

namespace HermiteSVP.Candidate

open Matrix

variable {n : ℕ}

/-! ## Generators as the columns of a matrix -/

/-- The first `k` generators as the columns of a matrix. -/
def colMat (G : ℕ → Vec n) (k : ℕ) : Matrix (Fin n) (Fin k) ℤ :=
  Matrix.of fun l i => G i l

/-- Extend a coefficient vector by a constant. -/
def extendBy (k : ℕ) (a : Fin k → ℤ) (d : ℤ) : ℕ → ℤ :=
  fun i => if h : i < k then a ⟨i, h⟩ else d

theorem extendBy_val (k : ℕ) (a : Fin k → ℤ) (d : ℤ) :
    (fun i : Fin k => extendBy k a d i) = a := by
  funext i
  simp [extendBy]

theorem comb_eq_mulVec (G : ℕ → Vec n) (k : ℕ) (z : ℕ → ℤ) :
    comb G k z = colMat G k *ᵥ (fun i : Fin k => z i) := by
  funext l
  simp [comb, colMat, Matrix.mulVec, dotProduct, Finset.sum_range, mul_comm]

theorem mem_lat_iff (G : ℕ → Vec n) (k : ℕ) (v : Vec n) :
    v ∈ lat G k ↔ ∃ a : Fin k → ℤ, v = colMat G k *ᵥ a := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, comb_eq_mulVec G k z⟩
  · rintro ⟨a, rfl⟩
    refine ⟨extendBy k a 0, ?_⟩
    rw [comb_eq_mulVec, extendBy_val]

theorem mulVec_mem_lat (G : ℕ → Vec n) (k : ℕ) (a : Fin k → ℤ) :
    colMat G k *ᵥ a ∈ lat G k :=
  (mem_lat_iff G k _).2 ⟨a, rfl⟩

theorem Indep.eq_zero_of_mulVec {G : ℕ → Vec n} {k : ℕ} (h : Indep G k) (a : Fin k → ℤ)
    (ha : colMat G k *ᵥ a = 0) : a = 0 := by
  have h1 : comb G k (extendBy k a 0) = 0 := by
    rw [comb_eq_mulVec, extendBy_val, ha]
  funext i
  have := h _ h1 i i.2
  simpa [extendBy] using this

theorem Indep.of_mulVec {G : ℕ → Vec n} {k : ℕ}
    (h : ∀ a : Fin k → ℤ, colMat G k *ᵥ a = 0 → a = 0) : Indep G k := by
  intro z hz i hi
  rw [comb_eq_mulVec] at hz
  exact congrFun (h _ hz) ⟨i, hi⟩

theorem Indep.succ_relation {G : ℕ → Vec n} {k : ℕ} (h : Indep G (k + 1)) (a : Fin k → ℤ)
    (d : ℤ) (ha : colMat G k *ᵥ a = d • G k) : a = 0 ∧ d = 0 := by
  have h1 : comb G (k + 1) (extendBy k a (-d)) = 0 := by
    have h2 : comb G (k + 1) (extendBy k a (-d)) =
        comb G k (extendBy k a (-d)) + extendBy k a (-d) k • G k := by
      simp [comb, Finset.sum_range_succ]
    rw [h2, comb_eq_mulVec, extendBy_val, ha]
    simp [extendBy]
  have h3 := h _ h1
  constructor
  · funext i
    have := h3 i (Nat.lt_succ_of_lt i.2)
    simpa [extendBy] using this
  · have := h3 k (Nat.lt_succ_self k)
    simpa [extendBy] using this

/-! ## Gram determinant and the orthogonal part of a further vector -/

section Core

variable {k : ℕ}

/-- Determinant of the Gram matrix of the columns of `P`. -/
def gramDet (P : Matrix (Fin n) (Fin k) ℤ) : ℤ := (Pᵀ * P).det

/-- Coefficients of `gramDet P` times the projection of `b` on the column span. -/
def projCoeff (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n) : Fin k → ℤ :=
  (Pᵀ * P).adjugate *ᵥ (Pᵀ *ᵥ b)

/-- `gramDet P` times the component of `b` orthogonal to the column span. -/
def orthPart (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n) : Vec n :=
  gramDet P • b - P *ᵥ projCoeff P b

theorem mulVec_dot_mulVec (P : Matrix (Fin n) (Fin k) ℤ) (v w : Fin k → ℤ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ w) = (Pᵀ * P) *ᵥ v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]

theorem gramDet_ne_zero (P : Matrix (Fin n) (Fin k) ℤ)
    (hP : ∀ a : Fin k → ℤ, P *ᵥ a = 0 → a = 0) : gramDet P ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  apply hP
  have : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
    rw [mulVec_dot_mulVec, hGv, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp this

theorem transpose_mulVec_orthPart (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n) :
    Pᵀ *ᵥ orthPart P b = 0 := by
  unfold orthPart projCoeff gramDet
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

theorem orthPart_dot_mulVec (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n) (c : Fin k → ℤ) :
    orthPart P b ⬝ᵥ (P *ᵥ c) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_mulVec_orthPart,
    zero_dotProduct]

theorem smul_decomp (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n) (a : Fin k → ℤ) (ν : ℤ) :
    gramDet P • (P *ᵥ a + ν • b) =
      P *ᵥ (gramDet P • a + ν • projCoeff P b) + ν • orthPart P b := by
  unfold orthPart
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  module

theorem norm_identity (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n) (a : Fin k → ℤ) (ν : ℤ) :
    gramDet P ^ 2 * ((P *ᵥ a + ν • b) ⬝ᵥ (P *ᵥ a + ν • b)) =
      (P *ᵥ (gramDet P • a + ν • projCoeff P b)) ⬝ᵥ
          (P *ᵥ (gramDet P • a + ν • projCoeff P b)) +
        ν ^ 2 * (orthPart P b ⬝ᵥ orthPart P b) := by
  have h1 : (gramDet P • (P *ᵥ a + ν • b)) ⬝ᵥ (gramDet P • (P *ᵥ a + ν • b)) =
      gramDet P ^ 2 * ((P *ᵥ a + ν • b) ⬝ᵥ (P *ᵥ a + ν • b)) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← h1, smul_decomp]
  generalize gramDet P • a + ν • projCoeff P b = c
  have h2 : P *ᵥ c ⬝ᵥ orthPart P b = 0 := by
    rw [dotProduct_comm, orthPart_dot_mulVec]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    orthPart_dot_mulVec, h2, smul_eq_mul]
  ring

/-- Centered division by `2 * D`. -/
theorem exists_centered (D t : ℤ) (hD : D ≠ 0) : ∃ h : ℤ, |t - 2 * D * h| ≤ |D| := by
  have key : ∀ A : ℤ, 0 < A → ∃ h : ℤ, |t - 2 * A * h| ≤ A := by
    intro A hA
    have hN : (0 : ℤ) < 2 * A := by linarith
    have h1 := Int.emod_nonneg t hN.ne'
    have h2 := Int.emod_lt_of_pos t hN
    have h3 := Int.emod_add_mul_ediv t (2 * A)
    by_cases hc : t % (2 * A) ≤ A
    · refine ⟨t / (2 * A), ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨t / (2 * A) + 1, ?_⟩
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨h, hh⟩ := key |D| (abs_pos.mpr hD)
  rcases abs_choice D with hD' | hD'
  · refine ⟨h, ?_⟩
    rw [hD'] at hh ⊢
    exact hh
  · refine ⟨-h, ?_⟩
    rw [hD'] at hh ⊢
    have : t - 2 * D * -h = t - 2 * -D * h := by ring
    rw [this]
    exact hh

theorem abs_mulVec_le (P : Matrix (Fin n) (Fin k) ℤ) (c : Fin k → ℤ) (C d : ℤ)
    (hC : ∀ l, ∑ i, |P l i| ≤ C) (hd : 0 ≤ d) (hc : ∀ i, |c i| ≤ d) (l : Fin n) :
    |(P *ᵥ c) l| ≤ C * d := by
  calc |(P *ᵥ c) l| = |∑ i, P l i * c i| := rfl
    _ ≤ ∑ i, |P l i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |P l i| * |c i| := by simp only [abs_mul]
    _ ≤ ∑ i, |P l i| * d := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)
    _ = (∑ i, |P l i|) * d := by rw [Finset.sum_mul]
    _ ≤ C * d := mul_le_mul_of_nonneg_right (hC l) hd

theorem dot_self_mulVec_le (P : Matrix (Fin n) (Fin k) ℤ) (c : Fin k → ℤ) (C d : ℤ)
    (hC : ∀ l, ∑ i, |P l i| ≤ C) (hd : 0 ≤ d) (hc : ∀ i, |c i| ≤ d) :
    (P *ᵥ c) ⬝ᵥ (P *ᵥ c) ≤ n * (C * d) ^ 2 := by
  have h1 : ∀ l, (P *ᵥ c) l * (P *ᵥ c) l ≤ (C * d) ^ 2 := by
    intro l
    have := abs_mulVec_le P c C d hC hd hc l
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc (P *ᵥ c) ⬝ᵥ (P *ᵥ c) = ∑ l, (P *ᵥ c) l * (P *ᵥ c) l := rfl
    _ ≤ ∑ _l : Fin n, (C * d) ^ 2 := Finset.sum_le_sum fun l _ => h1 l
    _ = n * (C * d) ^ 2 := by simp

/-- Matrix form of the comparison: reducing the coefficients modulo `2` and the
multiplier to its parity does not lengthen the vector, when `N` is large. -/
theorem far_core (P : Matrix (Fin n) (Fin k) ℤ) (b : Vec n)
    (hP : ∀ a : Fin k → ℤ, P *ᵥ a = 0 → a = 0)
    (hb : ∀ (a : Fin k → ℤ) (d : ℤ), P *ᵥ a = d • b → d = 0)
    (C : ℤ) (hC : ∀ l, ∑ i, |P l i| ≤ C)
    (N : ℤ) (hN : n * (C * |gramDet P|) ^ 2 ≤ N ^ 2)
    (a : Fin k → ℤ) (μ μ' : ℤ) (hμ : 2 ≤ |μ|) (hμ' : |μ'| ≤ 1) :
    ∃ h : Fin k → ℤ,
      (P *ᵥ (a - 2 • h) + (μ' * N) • b) ⬝ᵥ (P *ᵥ (a - 2 • h) + (μ' * N) • b) ≤
        (P *ᵥ a + (μ * N) • b) ⬝ᵥ (P *ᵥ a + (μ * N) • b) := by
  have hD0 : gramDet P ≠ 0 := gramDet_ne_zero P hP
  have hq0 : orthPart P b ≠ 0 := by
    intro h0
    apply hD0
    apply hb (projCoeff P b)
    unfold orthPart at h0
    exact (sub_eq_zero.mp h0).symm
  have hq : 1 ≤ orthPart P b ⬝ᵥ orthPart P b := by
    have h1 : 0 ≤ orthPart P b ⬝ᵥ orthPart P b :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : orthPart P b ⬝ᵥ orthPart P b ≠ 0 := fun h => hq0 (dotProduct_self_eq_zero.mp h)
    omega
  choose h hh using fun i =>
    exists_centered (gramDet P) (gramDet P * a i + (μ' * N) * projCoeff P b i) hD0
  refine ⟨h, ?_⟩
  have key1 := norm_identity P b a (μ * N)
  have key2 := norm_identity P b (a - 2 • h) (μ' * N)
  have hR : (P *ᵥ (gramDet P • (a - 2 • h) + (μ' * N) • projCoeff P b)) ⬝ᵥ
      (P *ᵥ (gramDet P • (a - 2 • h) + (μ' * N) • projCoeff P b)) ≤ N ^ 2 := by
    refine le_trans (dot_self_mulVec_le P _ C |gramDet P| hC (abs_nonneg _) ?_) hN
    intro i
    have := hh i
    have e : (gramDet P • (a - 2 • h) + (μ' * N) • projCoeff P b) i =
        gramDet P * a i + μ' * N * projCoeff P b i - 2 * gramDet P * h i := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [e]
    exact this
  have hR0 : 0 ≤ (P *ᵥ (gramDet P • a + (μ * N) • projCoeff P b)) ⬝ᵥ
      (P *ᵥ (gramDet P • a + (μ * N) • projCoeff P b)) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hD2 : 0 < gramDet P ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hD2
  rw [key1, key2]
  set qq := orthPart P b ⬝ᵥ orthPart P b
  have hμ2 : 4 ≤ μ ^ 2 := by
    have : (2 : ℤ) ^ 2 ≤ |μ| ^ 2 := pow_le_pow_left₀ (by norm_num) hμ 2
    rw [sq_abs] at this
    linarith
  have hμ'2 : μ' ^ 2 ≤ 1 := by
    have : |μ'| ^ 2 ≤ (1 : ℤ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ' 2
    rw [sq_abs] at this
    linarith
  have hN2 : 0 ≤ N ^ 2 := sq_nonneg _
  have hT : N ^ 2 ≤ N ^ 2 * qq := le_mul_of_one_le_right hN2 hq
  have hT0 : 0 ≤ N ^ 2 * qq := le_trans hN2 hT
  have e1 : (μ' * N) ^ 2 * qq = μ' ^ 2 * (N ^ 2 * qq) := by ring
  have e2 : (μ * N) ^ 2 * qq = μ ^ 2 * (N ^ 2 * qq) := by ring
  rw [e1, e2]
  have i1 : μ' ^ 2 * (N ^ 2 * qq) ≤ 1 * (N ^ 2 * qq) := mul_le_mul_of_nonneg_right hμ'2 hT0
  have i2 : 4 * (N ^ 2 * qq) ≤ μ ^ 2 * (N ^ 2 * qq) := mul_le_mul_of_nonneg_right hμ2 hT0
  linarith

end Core

/-! ## The numerical bound and the main statement -/

theorem far_num_bound (n k m J d : ℕ) (hk : k < n) (hnm : n ≤ m) (hJ : 8 * m ^ 2 ≤ J)
    (hd : d ≤ k.factorial * (n * 4 ^ m) ^ k) :
    n * (k * 2 ^ m * d) ^ 2 ≤ (2 ^ J) ^ 2 := by
  have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
  have hn2 : n ≤ 2 ^ m := by omega
  have hk2 : k ≤ 2 ^ m := by omega
  have h1 : k.factorial ≤ 2 ^ (m * k) := by
    calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      _ ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left hk2 k
      _ = 2 ^ (m * k) := by rw [pow_mul]
  have h2 : (n * 4 ^ m) ^ k ≤ 2 ^ (3 * m * k) := by
    calc (n * 4 ^ m) ^ k ≤ (2 ^ m * 4 ^ m) ^ k := by gcongr
      _ = 2 ^ (3 * m * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        ring
  have h3 : d ≤ 2 ^ (4 * m * k) := by
    calc d ≤ k.factorial * (n * 4 ^ m) ^ k := hd
      _ ≤ 2 ^ (m * k) * 2 ^ (3 * m * k) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (4 * m * k) := by
        rw [← pow_add]
        congr 1
        ring
  calc n * (k * 2 ^ m * d) ^ 2 ≤ 2 ^ m * (2 ^ m * 2 ^ m * 2 ^ (4 * m * k)) ^ 2 := by gcongr
    _ = 2 ^ (5 * m + 8 * m * k) := by
        rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (2 * J) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h4 : k + 1 ≤ m := by omega
        have h5 : m * (k + 1) ≤ m * m := Nat.mul_le_mul_left m h4
        nlinarith
    _ = (2 ^ J) ^ 2 := by rw [← pow_mul, mul_comm]

theorem far_of_bound {cols : ℕ → Vec n} {k : ℕ} (hI : Indep cols (k + 1)) (hk : k < n)
    (m : ℕ) (hm : ∀ j ≤ k, ∀ i, (cols j i).natAbs < 2 ^ m) (hnm : n ≤ m)
    (J : ℕ) (hJ : 8 * m ^ 2 ≤ J) :
    Far (lat cols k) ((2 : ℤ) ^ J • cols k) := by
  have hentry : ∀ l (i : Fin k), |colMat cols k l i| ≤ 2 ^ m := by
    intro l i
    have := hm i (le_of_lt i.2) l
    rw [Int.abs_eq_natAbs]
    show ((cols i l).natAbs : ℤ) ≤ 2 ^ m
    exact_mod_cast this.le
  have hP : ∀ a : Fin k → ℤ, colMat cols k *ᵥ a = 0 → a = 0 := fun a ha =>
    (hI.succ_relation a 0 (by rw [zero_smul]; exact ha)).1
  have hb : ∀ (a : Fin k → ℤ) (d : ℤ), colMat cols k *ᵥ a = d • cols k → d = 0 :=
    fun a d ha => (hI.succ_relation a d ha).2
  have hC : ∀ l, ∑ i, |colMat cols k l i| ≤ (k : ℤ) * 2 ^ m := by
    intro l
    calc ∑ i, |colMat cols k l i| ≤ ∑ _i : Fin k, (2 : ℤ) ^ m :=
          Finset.sum_le_sum fun i _ => hentry l i
      _ = k * 2 ^ m := by simp
  have hG : ∀ i j, |((colMat cols k)ᵀ * colMat cols k) i j| ≤ (n : ℤ) * 4 ^ m := by
    intro i j
    calc |((colMat cols k)ᵀ * colMat cols k) i j|
          = |∑ l, colMat cols k l i * colMat cols k l j| := rfl
      _ ≤ ∑ l, |colMat cols k l i * colMat cols k l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin n, (4 : ℤ) ^ m := by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul, show (4 : ℤ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
          exact mul_le_mul (hentry l i) (hentry l j) (abs_nonneg _) (by positivity)
      _ = n * 4 ^ m := by simp
  have hdet : |gramDet (colMat cols k)| ≤ (k.factorial : ℤ) * ((n : ℤ) * 4 ^ m) ^ k := by
    have := Matrix.det_le (A := (colMat cols k)ᵀ * colMat cols k) (abv := AbsoluteValue.abs)
      (x := (n : ℤ) * 4 ^ m) hG
    simpa [gramDet] using this
  have hN : (n : ℤ) * ((k : ℤ) * 2 ^ m * |gramDet (colMat cols k)|) ^ 2 ≤ ((2 : ℤ) ^ J) ^ 2 := by
    have hd : (gramDet (colMat cols k)).natAbs ≤ k.factorial * (n * 4 ^ m) ^ k := by
      rw [← Int.natCast_natAbs] at hdet
      exact_mod_cast hdet
    have h := far_num_bound n k m J _ hk hnm hJ hd
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  intro m₀ hm₀ μ hμ
  obtain ⟨a, rfl⟩ := (mem_lat_iff cols k m₀).1 hm₀
  have hμ' : |μ % 2| ≤ 1 := by
    rcases Int.emod_two_eq_zero_or_one μ with h | h <;> rw [h] <;> norm_num
  obtain ⟨h, hh⟩ := far_core (colMat cols k) (cols k) hP hb _ hC _ hN a μ (μ % 2) hμ hμ'
  refine ⟨colMat cols k *ᵥ (a - 2 • h), mulVec_mem_lat cols k _, μ % 2, hμ', ⟨μ / 2, ?_⟩,
    ⟨colMat cols k *ᵥ h, mulVec_mem_lat cols k _, ?_⟩, ?_⟩
  · have := Int.emod_add_mul_ediv μ 2
    omega
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    abel
  · simp only [smul_smul]
    exact hh

-- #print axioms far_of_bound

end HermiteSVP.Candidate
