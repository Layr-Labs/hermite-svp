import Submission.FPEnumMath
import Submission.Blichfeldt1914

/-! Projected Hermite bounds for the actual rational form used by the BKZ oracle. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
set_option maxHeartbeats 0
set_option maxRecDepth 50000

noncomputable def blockDiag {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat)
    (haq : a+q ≤ k) (i : Fin q) : ℝ :=
  (gsSqQ B (a+i.val) (by omega) : ℝ)

noncomputable def blockMu {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat)
    (haq : a+q ≤ k) (j i : Fin q) : ℝ :=
  (gsMuQ B (a+j.val) (a+i.val) (by omega) (by omega) : ℝ)

noncomputable def blockTri {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat)
    (haq : a+q ≤ k) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j => Real.sqrt (blockDiag B a q haq i) *
    if i = j then 1 else if i < j then blockMu B a q haq j i else 0

theorem blockTri_upper {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat)
    (haq : a+q ≤ k) : (blockTri B a q haq).IsUpperTriangular := by
  intro i j h
  change j < i at h
  simp [blockTri, ne_of_gt h, not_lt_of_ge h.le]

theorem blockTri_diag {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat)
    (haq : a+q ≤ k) (i : Fin q) : blockTri B a q haq i i = Real.sqrt (blockDiag B a q haq i) := by
  simp [blockTri]

private theorem blockDiag_pos {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (a q : Nat) (haq : a+q ≤ k) (i : Fin q) :
    0 < blockDiag B a q haq i := by
  unfold blockDiag
  exact Rat.cast_pos.mpr (bStar_props B hdet (a+i.val) (by omega)).2.1

noncomputable def blockExtend {q : Nat} (x : Fin q → Int) (t : Nat) : Int :=
  if h : t < q then x ⟨t,h⟩ else 0

private theorem blockTri_norm {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (a q : Nat) (haq : a+q ≤ k) (x : Fin q → Int) :
    (∑ i : Fin q, ((blockTri B a q haq).mulVec (fun j => (x j : ℝ)) i)^2) =
      (fpProjQForm B a q haq (blockExtend x) : ℝ) := by
  unfold fpProjQForm
  rw [← Fin.sum_univ_eq_sum_range (n := q)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, dite_true, Matrix.mulVec, dotProduct, blockExtend]
  have heq : ∑ j : Fin q, blockTri B a q haq i j * (x j : ℝ) =
      Real.sqrt (blockDiag B a q haq i) * ((x i : ℝ) +
        ∑ j ∈ Finset.Ioi i, (x j : ℝ) * blockMu B a q haq j i) := by
    simp only [blockTri, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hs : ∀ j : Fin q, (if i = j then 1 else if i < j then blockMu B a q haq j i else 0) * (x j : ℝ) =
        (if i = j then (x j : ℝ) else 0) + (if i < j then (x j : ℝ) * blockMu B a q haq j i else 0) := by
      intro j
      by_cases he : i = j
      · subst j; simp
      · by_cases hl : i < j <;> simp [he,hl,mul_comm]
    simp_rw [hs, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin q, if i = j then (x j : ℝ) else 0) = (x i : ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [h1, ← Finset.sum_filter]
    have hh : (Finset.univ.filter (fun j : Fin q => i < j)) = Finset.Ioi i := by ext j; simp
    rw [hh]
  rw [heq, mul_pow, Real.sq_sqrt (blockDiag_pos hdet a q haq i).le]
  unfold blockDiag
  let f : Nat → ℝ := fun n => if ht : n < q then if i.val < n then
      (blockExtend x n : ℝ) * (gsMuQ B (a+n) (a+i.val) (by omega) (by omega) : ℝ) else 0 else 0
  have h1 : (∑ j ∈ Finset.Ioi i, (x j : ℝ) * blockMu B a q haq j i) =
    ∑ t : Fin q, f t.val := by
    unfold f
    simp only [Fin.isLt, dite_true, blockExtend, blockMu, ← Fin.lt_def]
    rw [← Finset.sum_filter]
    congr 1; ext j; simp [Finset.mem_Ioi]
  have hsum := Fin.sum_univ_eq_sum_range f q
  rw [h1, hsum]
  have hfilt : (Finset.range q).filter (fun t => i.val < t) = Finset.Ico (i.val+1) q := by
    ext t; simp [Finset.mem_Ico]; omega
  push_cast
  congr 2
  congr 1
  rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htq := Finset.mem_range.mp ht
  simp [htq,blockExtend,f]

/-- The Blichfeldt bound applies to each projected block, not just full-rank integer bases. -/
theorem projected_hermite {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (a q : Nat) (hq : 1 ≤ q) (haq : a+q ≤ k) :
    ∃ x : Nat → Int, (∃ t < q, x t ≠ 0) ∧
      (fpProjQForm B a q haq x : ℝ) ≤
      (2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / q) *
        (∏ i : Fin q, blockDiag B a q haq i) ^ ((1 : ℝ) / q) := by
  let T := blockTri B a q haq
  have hd : ∀ i : Fin q, 0 < T i i := fun i => by
    rw [show T i i = _ from blockTri_diag B a q haq i]
    exact Real.sqrt_pos.mpr (blockDiag_pos hdet a q haq i)
  have hdetT : T.det = ∏ i : Fin q, T i i := Matrix.det_of_isUpperTriangular (blockTri_upper B a q haq)
  have hpos : 0 < T.det := by rw [hdetT]; exact Finset.prod_pos fun i _ => hd i
  obtain ⟨v,hv,hbound⟩ := HermiteSVP.Blichfeldt.blichfeldt_svp_sq hq T hpos.ne'
  refine ⟨blockExtend v, ?_, ?_⟩
  · by_contra hn
    apply hv; ext i
    by_contra hi
    exact hn ⟨i.val,i.isLt,by simpa [blockExtend,i.isLt] using hi⟩
  · rw [blockTri_norm hdet a q haq v] at hbound
    have heq : |T.det| ^ ((2 : ℝ) / q) = (∏ i : Fin q, blockDiag B a q haq i) ^ ((1 : ℝ) / q) := by
      rw [abs_of_pos hpos, show (2 : ℝ) / q = 2 * (1 / q) by ring, Real.rpow_mul hpos.le, Real.rpow_two, hdetT, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show T i i = _ from blockTri_diag B a q haq i, Real.sq_sqrt (blockDiag_pos hdet a q haq i).le]
    simpa [heq] using hbound

private def blockOddProd (r : Nat) : Nat :=
  ∏ i ∈ Finset.range r, (2 * i + 1)

def gammaMilli (q : Nat) : Nat :=
  [0,1000,1274,1418,1560,1699,1837,1973,2108,2241,2374,2506,2637,2767,2897,3026,3154,3283,3410,3538,3665,3792,3918,4044,4170,4295,4421,4546,4671,4795,4920,5044,5168].getD q 0

private theorem blichfeldt_even_nat :
    ∀ m ∈ Finset.Icc 1 16, (m + 1).factorial * 2000000000 ^ m ≤ (gammaMilli (m+m) * 3141592) ^ m := by decide

private theorem blichfeldt_odd_nat :
    ∀ m ∈ Finset.Icc 1 15,
      (blockOddProd (m + 2)) ^ 2 * 3141593 * 2000000000 ^ (2 * m + 1) ≤
        4 ^ (m + 2) * 1000000 * (gammaMilli (2*m+1)*3141592) ^ (2*m+1) := by decide

theorem block_blichfeldt_bound {k : Nat} (hk1 : 2 ≤ k) (hk29 : k ≤ 32) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      (gammaMilli k : ℝ) / 1000 := by
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_lt : Real.pi < (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  set C : ℝ := ((gammaMilli k : ℝ) * 3141592) / 2000000000
  have hg : 0 < gammaMilli k := by interval_cases k <;> decide
  have hC_pos : 0 < C := by positivity
  have hC_le : C ≤ (Real.pi / 2) * ((gammaMilli k : ℝ) / 1000) := by
    have hg' : 0 ≤ (gammaMilli k : ℝ) := by positivity
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_right hpi6.le hg']
  have hG_sq_le : Real.Gamma ((k : ℝ) / 2 + 2) ^ 2 ≤ C ^ k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      have hm14 : m ≤ 16 := by omega
      have hG : Real.Gamma (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1).factorial : ℝ) := by
        rw [show (((m + m : Nat) : ℝ) / 2 + 2) = ((m + 1 : Nat) : ℝ) + 1 by push_cast; ring,
            Real.Gamma_nat_eq_factorial]
      have hnat := blichfeldt_even_nat m (Finset.mem_Icc.mpr ⟨hm1, hm14⟩)
      have hR : ((m + 1).factorial : ℝ) * (2000000000 : ℝ) ^ m ≤
          ((gammaMilli (m+m) : ℝ) * 3141592) ^ m := by exact_mod_cast hnat
      have hle : ((m + 1).factorial : ℝ) ≤ C ^ m := by
        dsimp only [C]; rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2000000000 : ℝ) ^ m)]; exact hR
      rw [hG, show m + m = m * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hle 2
    · have hm15 : m ≤ 15 := by omega
      have hm1 : 1 ≤ m := by omega
      have hG_half : ∀ r : Nat, Real.Gamma ((r : ℝ) + 1 / 2) =
          ((blockOddProd r : ℝ) / (2 : ℝ) ^ r) * Real.sqrt Real.pi := by
        intro r
        induction r with
        | zero =>
          simp [blockOddProd]
          rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          exact Real.Gamma_one_half_eq
        | succ r ih =>
          rw [Nat.cast_succ, show (r : ℝ) + 1 + 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
              Real.Gamma_add_one (by positivity), ih]
          have hodd : blockOddProd (r + 1) = blockOddProd r * (2 * r + 1) := by
            unfold blockOddProd; rw [Finset.prod_range_succ]
          rw [hodd]; push_cast; rw [pow_succ]; ring
      have hG : Real.Gamma (((2 * m + 1 : Nat) : ℝ) / 2 + 2) =
          ((blockOddProd (m + 2) : ℝ) / (2 : ℝ) ^ (m + 2)) * Real.sqrt Real.pi := by
        rw [show (((2 * m + 1 : Nat) : ℝ) / 2 + 2) = ((m + 2 : Nat) : ℝ) + 1 / 2 by push_cast; ring]
        exact hG_half (m + 2)
      rw [hG, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
      have h2pow : ((2 : ℝ) ^ (m + 2)) ^ 2 = (4 : ℝ) ^ (m + 2) := by
        rw [← pow_mul, mul_comm (m + 2) 2, pow_mul]; norm_num
      rw [h2pow]
      have hstep1 : (blockOddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * Real.pi ≤
          (blockOddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hnat := blichfeldt_odd_nat m (Finset.mem_Icc.mpr ⟨hm1, hm15⟩)
      have hR : (blockOddProd (m + 2) : ℝ) ^ 2 * 3141593 * (2000000000 : ℝ) ^ (2 * m + 1) ≤
          (4 : ℝ) ^ (m + 2) * 1000000 * ((gammaMilli (2*m+1) : ℝ)*3141592) ^ (2 * m + 1) := by exact_mod_cast hnat
      have hstep2 : (blockOddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) ≤
          C ^ (2 * m + 1) := by
        dsimp only [C]
        rw [div_pow, show (blockOddProd (m + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (m + 2) * (3141593 / 1000000 : ℝ) =
            ((blockOddProd (m + 2) : ℝ) ^ 2 * 3141593) / ((4 : ℝ) ^ (m + 2) * 1000000) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_comm (((gammaMilli (2*m+1) : ℝ)*3141592) ^ (2 * m + 1))]
        exact hR
      exact hstep1.trans hstep2
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hGrpow : Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤ C := by
    have h1 : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) ≤ (C ^ k) ^ ((k : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hG_sq_le (by positivity)
    have hL : (Real.Gamma ((k : ℝ) / 2 + 2) ^ 2) ^ ((k : ℝ)⁻¹) =
        Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (Real.Gamma ((k : ℝ) / 2 + 2)) 2, ← Real.rpow_mul hG_pos.le]
      congr 1
    have hR : (C ^ k) ^ ((k : ℝ)⁻¹) = C := by
      rw [← Real.rpow_natCast C k, ← Real.rpow_mul hC_pos.le, mul_inv_cancel₀ hk0, Real.rpow_one]
    rwa [hL, hR] at h1
  have hmul : (2 / Real.pi) * Real.Gamma ((k : ℝ) / 2 + 2) ^ ((2 : ℝ) / (k : ℝ)) ≤
      (2 / Real.pi) * ((Real.pi / 2) * ((gammaMilli k : ℝ) / 1000)) :=
    mul_le_mul_of_nonneg_left (hGrpow.trans hC_le) (by positivity)
  have hcancel : (2 / Real.pi) * ((Real.pi / 2) * ((gammaMilli k : ℝ) / 1000)) =
      ((gammaMilli k : ℝ) / 1000) := by
    field_simp [hpi_pos.ne']
  linarith



/-- A positive prefix-volume inequality implies the affine log-volume
propagation recurrence. This theorem uses squared prefix covolumes;
it does not assert that the RV64 insertion/LLL realizes them. -/
theorem prefix_log_propagation {q : Nat} {X Y Z C : ℝ}
    (hq : 1 ≤ q) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hC : 0 < C)
    (hstep : Y ≤ X * C * (Z/X) ^ ((1 : ℝ)/q)) :
    (q : ℝ) * Real.log Y ≤ ((q : ℝ)-1)*Real.log X + Real.log Z + (q : ℝ)*Real.log C := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlog := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hY)
    (Set.mem_Ioi.mpr (by positivity : 0 < X * C * (Z/X) ^ ((1 : ℝ)/q))) hstep
  rw [Real.log_mul (mul_ne_zero hX.ne' hC.ne') (by positivity : (Z/X) ^ ((1 : ℝ)/q) ≠ 0),
    Real.log_mul hX.ne' hC.ne', Real.log_rpow (by positivity), Real.log_div hZ.ne' hX.ne'] at hlog
  have h := mul_le_mul_of_nonneg_left hlog hqR.le
  have he : (q : ℝ) * (Real.log X + Real.log C + 1 / (q : ℝ) * (Real.log Z - Real.log X)) =
      ((q : ℝ)-1)*Real.log X + Real.log Z + (q : ℝ)*Real.log C := by field_simp [hqR.ne']; ring
  exact h.trans_eq he

#print axioms prefix_log_propagation

#print axioms projected_hermite
#print axioms block_blichfeldt_bound
end HermiteSVP.Gen
