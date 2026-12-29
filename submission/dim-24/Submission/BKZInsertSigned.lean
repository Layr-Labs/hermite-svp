import Submission.BKZInsertPhysical
import Submission.BKZAcceptedRestore
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

theorem getS_one_eq_toInt (s : State) (ptr : Nat) :
    getS s ptr FP_L_B = (rdW s ptr).toInt := by
  unfold getS getU
  simp only [FP_L_B,Finset.sum_range_one, mul_zero, add_zero, pow_zero, one_mul, Nat.mul_one]
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt := (rdW s ptr).isLt
  split_ifs <;> omega

theorem rdW_of_getS_one {s : State} {ptr : Nat} {z : Int}
    (h : getS s ptr FP_L_B = z) : rdW s ptr = BitVec.ofInt 64 z := by
  rw [getS_one_eq_toInt] at h
  rw [← h,BitVec.ofInt_toInt]

theorem ofInt_sum64 {ι : Type*} (T : Finset ι) (f : ι → Int) :
    BitVec.ofInt 64 (∑ i ∈ T, f i) = ∑ i ∈ T, BitVec.ofInt 64 (f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => simp only [Finset.sum_insert hi,BitVec.ofInt_add,ih]

/-- Convert the local projected block coefficients to the exact full-row
linear combination. This is the combination computed by the RV64 dot loop. -/
theorem blockCoeff_sum {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (haq : a+q ≤ k) (c : Fin k) :
    ∑ i : Fin k, blockCoeff a q x i * B i c =
      ∑ t ∈ Finset.range q, if ht : t < q then x t * B ⟨a+t,by omega⟩ c else 0 := by
  let T := Finset.univ.filter (fun i : Fin k => a ≤ i.val ∧ i.val < a+q)
  have he : (∑ i : Fin k, blockCoeff a q x i * B i c) =
      ∑ i ∈ T, blockCoeff a q x i * B i c := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hn' : ¬(a ≤ i.val ∧ i.val < a+q) := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [blockCoeff,hn']
  rw [he]; symm
  let i0 := c
  refine Finset.sum_nbij (fun t : Nat => if ht : t < q then (⟨a+t,by omega⟩ : Fin k) else i0) ?_ ?_ ?_ ?_
  · intro t ht; have h := Finset.mem_range.mp ht
    simp [T,h,show a+t < a+q by omega]
  · intro t ht u hu h
    simp only [Finset.mem_range.mp ht,Finset.mem_range.mp hu,dite_true,Fin.mk.injEq] at h
    omega
  · intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    refine ⟨i.val-a,Finset.mem_range.mpr (by omega),?_⟩
    simp only [show i.val-a < q by omega,dite_true]
    apply Fin.ext; simp; omega
  · intro t ht
    have hh := Finset.mem_range.mp ht
    simp [hh,blockCoeff,show a ≤ a+t ∧ a+t < a+q by omega]

/-- The complete word-level result from the actual physical insertion
has the required signed matrix semantics. The only required fit
hypothesis is the one proved by insertBasis_row_bound. -/
theorem inserted_memory_signed {k a q bb tmp cp : Nat}
    {s sf : State} (B : Fin k → Fin k → Int) (x : Nat → Int)
    (haq : a+q ≤ k) (ha : a < k+1)
    (hlim : bb+k*(8*k)+8*k < 2^64)
    (hsep : bb+k*(8*k)+8*k ≤ tmp)
    (hB : ∀ r c (hr : r < k) (hc : c < k),
      getS s (bb+r*(8*k)+8*c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩)
    (hX : ∀ t < q, rdW s (cp+8*t) = BitVec.ofInt 64 (x t))
    (hrow : ∀ r (hr : r < k+1), rowSqQ
      (padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x))) r hr ≤ fpParamsBKZ.S1^2)
    (hnew : ∀ j < k, rdW sf (bb+a*(8*k)+8*j) =
      ∑ t ∈ Finset.range q, rdW s (cp+8*t)*rdW s (bb+a*(8*k)+8*j+(8*k)*t))
    (hshift : ∀ j < (k-a)*k, rdW sf (bb+a*(8*k)+8*k+8*j) =
      rdW s (bb+a*(8*k)+8*j))
    (hframe : ∀ u < 2^64, (u < bb+a*(8*k) ∨ bb+k*(8*k)+8*k ≤ u) →
      (u < tmp ∨ tmp+8*k ≤ u) → rdW sf u = rdW s u) :
    ∀ r c (hr : r < k+1) (hc : c < k),
      getS sf (bb+r*(8*k)+8*c) FP_L_B =
        insertBasis B ⟨a,ha⟩ (blockCoeff a q x) ⟨r,hr⟩ ⟨c,hc⟩ := by
  intro r c hr hc
  by_cases hre : r = a
  · subst r
    rw [getS_one_eq_toInt,hnew c hc]
    let z := ∑ i : Fin k, blockCoeff a q x i * B i ⟨c,hc⟩
    have hz : (∑ t ∈ Finset.range q, rdW s (cp+8*t)*rdW s (bb+a*(8*k)+8*c+(8*k)*t)) =
        BitVec.ofInt 64 z := by
      unfold z
      rw [blockCoeff_sum B x haq,ofInt_sum64]
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [hX t ht',show bb+a*(8*k)+8*c+(8*k)*t = bb+(a+t)*(8*k)+8*c by ring,
        rdW_of_getS_one (hB (a+t) c (by omega) hc)]
      simp [ht',BitVec.ofInt_mul]
    rw [hz]
    have he : insertBasis B ⟨a,ha⟩ (blockCoeff a q x) ⟨a,hr⟩ ⟨c,hc⟩ = z := by
      simp [insertBasis,z]
    rw [he]
    have hb := entry_abs_le_of_rowSqQ (padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x)))
      hr (by linarith [fpParamsBKZ.hS1_ge]) (hrow a hr) (⟨c,hc⟩ : Fin k).castSucc
    have hb' : |(z : ℚ)| ≤ (2 : ℚ)^46 := by
      norm_num [padRows,hc,he,fpParamsBKZ,FPParams.S1] at hb ⊢
      exact hb
    have hbI : |z| ≤ (2 : Int)^46 := by exact_mod_cast hb'
    exact bv64_toInt_ofInt (by have := abs_le.mp hbI; omega) (by have := abs_le.mp hbI; omega)
  · by_cases hlt : r < a
    · have hsmall : bb+r*(8*k)+8*c < bb+a*(8*k) := by
        have h1 := Nat.mul_le_mul_right (8*k) (show r+1 ≤ a by omega)
        rw [Nat.add_mul,one_mul] at h1
        omega
      have hw := hframe _ (by have h2 := Nat.mul_le_mul_right (8*k) (show a ≤ k by omega); omega)
        (Or.inl hsmall) (Or.inl (by have h2 := Nat.mul_le_mul_right (8*k) (show a ≤ k by omega); omega))
      rw [getS_one_eq_toInt,hw,← getS_one_eq_toInt,hB r c (by omega) hc]
      have hfin : (⟨r,by omega⟩ : Fin k).castSucc < (⟨a,ha⟩ : Fin (k+1)) := by exact hlt
      change B ⟨r,by omega⟩ ⟨c,hc⟩ = insertBasis B ⟨a,ha⟩ (blockCoeff a q x) (⟨r,by omega⟩ : Fin k).castSucc ⟨c,hc⟩
      rw [← Fin.succAbove_of_castSucc_lt _ _ hfin]
      simp [insertBasis]
    · have hgt : a < r := by omega
      have hidx : (r-a-1)*k+c < (k-a)*k := by
        have h1 := Nat.mul_le_mul_right k (show r-a-1+1 ≤ k-a by omega)
        rw [Nat.add_mul,one_mul] at h1
        omega
      have hrw : bb+r*(8*k)+8*c = bb+a*(8*k)+8*k+8*((r-a-1)*k+c) := by
        have he : r = a+1+(r-a-1) := by omega
        conv_lhs => rw [he]
        ring
      rw [getS_one_eq_toInt,hrw,hshift _ hidx]
      have hrw' : bb+a*(8*k)+8*((r-a-1)*k+c) = bb+(r-1)*(8*k)+8*c := by
        have he : r-1 = a+(r-a-1) := by omega
        rw [he]; ring
      rw [hrw',← getS_one_eq_toInt,hB (r-1) c (by omega) hc]
      have hfin : (⟨a,ha⟩ : Fin (k+1)) ≤ (⟨r-1,by omega⟩ : Fin k).castSucc := by change a ≤ r-1; omega
      have he : (⟨r,hr⟩ : Fin (k+1)) = (⟨r-1,by omega⟩ : Fin k).succ := by apply Fin.ext; simp; omega
      rw [he,← Fin.succAbove_of_le_castSucc _ _ hfin]
      simp [insertBasis]

#print axioms inserted_memory_signed
end HermiteSVP.Gen
