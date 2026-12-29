import Submission.BKZPadGeometry
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

def unpadBasis {k : Nat} (C : Fin (k+1) → Fin (k+1) → Int) : Fin k → Fin k → Int :=
  fun i j => C i.castSucc j.castSucc

theorem unpad_cut {k : Nat} (C : Fin (k+1) → Fin (k+1) → Int) (hz : ∀ i, C i (Fin.last k) = 0) :
    padBasis (unpadBasis C) = cutRows C k := by
  funext i j
  refine Fin.lastCases ?_ (fun r => ?_) i
  · simp [padBasis,padRows,extendRows,cutRows]
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · simp [padBasis,padRows,extendRows,cutRows,hz,r.isLt]
    · simp [padBasis,padRows,extendRows,cutRows,unpadBasis,r.isLt,c.isLt]

theorem unpad_sameRowLat {k : Nat} (B C : Fin k → Fin k → Int)
    (h : SameRowLat (padBasis C) (padBasis B)) : SameRowLat C B := by
  have hh : ∀ (A E : Fin k → Fin k → Int), (∀ i, InRowLat (padBasis A) (padBasis E i)) → ∀ i, InRowLat A (E i) := by
    intro A E he i
    obtain ⟨cf,hcf⟩ := he i.castSucc
    refine ⟨fun j => cf j.castSucc,fun r => ?_⟩
    have hu := hcf r.castSucc
    simpa [padBasis,padRows,extendRows,Fin.sum_univ_castSucc,i.isLt,r.isLt] using hu
  exact ⟨hh C B h.1,hh B C h.2⟩

/-- Equality of integer row lattices implies the same absolute determinant.
No assumption about the particular sequence of unimodular operations. -/
theorem sameRowLat_det {k : Nat} {B C : Fin k → Fin k → Int}
    (h : SameRowLat C B) (hdet : (Matrix.of B).det ≠ 0) :
    (Matrix.of C).det ≠ 0 ∧ ((Matrix.of C).det).natAbs = ((Matrix.of B).det).natAbs := by
  classical
  choose v hv using h.1
  choose w hw using h.2
  have hB : Matrix.of B = Matrix.of v * Matrix.of C := by
    ext i j; simp [Matrix.mul_apply,hv]
  have hC : Matrix.of C = Matrix.of w * Matrix.of B := by
    ext i j; simp [Matrix.mul_apply,hw]
  have hbd := congrArg Matrix.det hB
  have hcd := congrArg Matrix.det hC
  rw [Matrix.det_mul] at hbd hcd
  have hn : (Matrix.of C).det ≠ 0 := by
    intro hz; rw [hz,mul_zero] at hbd; exact hdet hbd
  have hb' := congrArg Int.natAbs hbd
  have hc' := congrArg Int.natAbs hcd
  rw [Int.natAbs_mul] at hb' hc'
  have hbpos : 0 < (Matrix.of B).det.natAbs := Int.natAbs_pos.mpr hdet
  have hcpos : 0 < (Matrix.of C).det.natAbs := Int.natAbs_pos.mpr hn
  have h1 : (Matrix.of C).det.natAbs ≤ (Matrix.of B).det.natAbs := by
    have hpos : 0 < (Matrix.of v).det.natAbs := by
      by_contra hp
      have hh : (Matrix.of v).det.natAbs = 0 := by omega
      rw [hh,zero_mul] at hb'; omega
    calc _ = 1*(Matrix.of C).det.natAbs := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega : 1 ≤ (Matrix.of v).det.natAbs)
      _ = _ := hb'.symm
  have h2 : (Matrix.of B).det.natAbs ≤ (Matrix.of C).det.natAbs := by
    have hpos : 0 < (Matrix.of w).det.natAbs := by
      by_contra hp
      have hh : (Matrix.of w).det.natAbs = 0 := by omega
      rw [hh,zero_mul] at hc'; omega
    calc _ = 1*(Matrix.of B).det.natAbs := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega : 1 ≤ (Matrix.of w).det.natAbs)
      _ = _ := hc'.symm
  exact ⟨hn,le_antisymm h1 h2⟩

theorem unpad_cholesky {k : Nat} (C : Fin (k+1) → Fin (k+1) → Int)
    {MU : Nat → Nat → Int} {D : Nat → Int} {l : Nat}
    (hl : l ≤ k) (hz : ∀ i, C i (Fin.last k)=0)
    (inv : DepCholeskyInv C MU D l FP_P fpParamsBKZ.alpha)
    (hdet : (Matrix.of (unpadBasis C)).det ≠ 0) :
    FPCholeskyInv (unpadBasis C) MU D l FP_P fpParamsBKZ.alpha := by
  have hC : ∀ i : Fin k, C i.castSucc = padBasis (unpadBasis C) i.castSucc := by
    intro i
    rw [unpad_cut C hz]
    simp [cutRows,i.isLt]
  have hgs := fun j hj => gsSqQ_pad_prefix (unpadBasis C) C hC j hj
  have hmu := fun i j hi hj => gsMuQ_pad_prefix (unpadBasis C) C hC i j hi hj
  refine ⟨hl,hdet,inv.halpha_ge,inv.halpha_le,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 8) (by omega : k ≤ k+1)) (by norm_num : (0:ℚ) ≤ 10000)).trans inv.hP_big
  · intro a b ha hb; rw [← hmu a b (by omega) (by omega)]; exact inv.hmu a b ha hb
  · intro a ha; rw [← hgs a (by omega),← hgs (a+1) (by omega)]; exact inv.hlov a ha
  · intro a ha; rw [← hgs a (by omega)]; exact inv.hD_err a ha
  · intro a b ha hb; rw [← hmu a b (by omega) (by omega)]; exact inv.hMU_err a b ha hb

#print axioms unpad_sameRowLat
#print axioms sameRowLat_det
#print axioms unpad_cholesky
end HermiteSVP.FP
